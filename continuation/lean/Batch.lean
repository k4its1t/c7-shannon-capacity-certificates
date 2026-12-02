import Lean

namespace Batch

abbrev State (α : Type) := α → Prop

def contained {α : Type} (s t : State α) : Prop := ∀ x, s x → t x

def join {α : Type} (s t : State α) : State α := fun x => s x ∨ t x

def SmallAdd {α : Type} (k : Nat) (s t : State α) : Prop :=
  ∃ xs : List α, xs.length ≤ k ∧ ∀ x, t x → ¬ s x → x ∈ xs

def UnionClosed {α : Type} (ok : State α → Prop) : Prop :=
  ∀ s t, ok s → ok t → ok (join s t)

structure Obligation (α : Type) where
  trigger : α
  choices : List α

def Models {α : Type} (cs : List (Obligation α)) (s : State α) : Prop :=
  ∀ c ∈ cs, s c.trigger → ∃ x ∈ c.choices, s x

theorem models_union_closed {α : Type} (cs : List (Obligation α)) :
    UnionClosed (Models cs) := by
  intro s t hs ht c hc h
  cases h with
  | inl h =>
    obtain ⟨x, hx, hxs⟩ := hs c hc h
    exact ⟨x, hx, Or.inl hxs⟩
  | inr h =>
    obtain ⟨x, hx, hxt⟩ := ht c hc h
    exact ⟨x, hx, Or.inr hxt⟩

theorem join_small {α : Type} {k : Nat} {r s t : State α}
    (h : contained r s) (hs : SmallAdd k r t) : SmallAdd k s (join s t) := by
  obtain ⟨xs, hlen, hxs⟩ := hs
  refine ⟨xs, hlen, ?_⟩
  intro x hx hn
  cases hx with
  | inl hx => exact False.elim (hn hx)
  | inr hx => exact hxs x hx (fun hr => hn (h x hr))

inductive Walk {α : Type} (edge : State α → State α → Prop) :
    State α → State α → Prop where
  | nil (s) : Walk edge s s
  | cons {r s t} : edge r s → Walk edge s t → Walk edge r t

def Step {α : Type} (ok : State α → Prop) (k : Nat)
    (s t : State α) : Prop := ok t ∧ SmallAdd k s t

def Grow {α : Type} (ok : State α → Prop) (k : Nat)
    (s t : State α) : Prop := ok t ∧ contained s t ∧ SmallAdd k s t

/-- A walk with at most k additions at a time can be lifted by prefix unions
    to an increasing walk, starting at any feasible superset of its start. -/
theorem lift_walk {α : Type} {ok : State α → Prop} {k : Nat}
    (hu : UnionClosed ok) {r t : State α}
    (h : Walk (Step ok k) r t) :
    ∀ s, ok s → contained r s →
      ∃ u, contained t u ∧ Walk (Grow ok k) s u := by
  induction h with
  | nil r =>
    intro s _ hsub
    exact ⟨s, hsub, Walk.nil s⟩
  | @cons r mid t hfirst _ ih =>
    intro s hs hsub
    have hj : ok (join s mid) := hu s mid hs hfirst.1
    obtain ⟨u, hend, hwalk⟩ := ih (join s mid) hj (fun _ hx => Or.inr hx)
    exact ⟨u, hend, Walk.cons ⟨hj, (fun _ hx => Or.inl hx),
      join_small hsub hfirst.2⟩ hwalk⟩

def Stuck {α : Type} (ok : State α → Prop) (k : Nat) (s : State α) : Prop :=
  ∀ t, Grow ok k s t → contained t s

/-- A feasible deadlock contains every endpoint reachable from any state it
    contains, even for walks that are allowed to revert edits. -/
theorem deadlock_contains {α : Type} {ok : State α → Prop} {k : Nat}
    (hu : UnionClosed ok) {r t : State α}
    (h : Walk (Step ok k) r t) :
    ∀ s, ok s → Stuck ok k s → contained r s → contained t s := by
  induction h with
  | nil r =>
    intro _ _ _ hsub
    exact hsub
  | @cons r mid t hfirst _ ih =>
    intro s hs dead hsub
    have edge : Grow ok k s (join s mid) :=
      ⟨hu s mid hs hfirst.1, (fun _ hx => Or.inl hx), join_small hsub hfirst.2⟩
    exact ih s hs dead (fun x hx => dead _ edge x (Or.inr hx))

def Cover {α : Type} (edges : List (List α)) (s : State α) : Prop :=
  ∀ e ∈ edges, ∃ x ∈ e, s x

def SetCoverInstance {α : Type} (root : α) (edges : List (List α))
    (s : State α) : Prop :=
  (∀ x, s x → s root) ∧ (s root → Cover edges s)

/-- The first nonempty state in the construction must already cover all
    elements. This is the logical part of the minimum-batch reduction. -/
theorem nonempty_set_cover {α : Type} {s : State α}
    {root : α} {edges : List (List α)} (h : SetCoverInstance root edges s)
    (hne : ∃ x, s x) : s root ∧ Cover edges s := by
  obtain ⟨x, hx⟩ := hne
  have hr := h.1 x hx
  exact ⟨hr, h.2 hr⟩

theorem cover_grows {α : Type} {s t : State α}
    {root : α} {edges : List (List α)} (h : SetCoverInstance root edges s)
    (hr : s root) (hst : contained s t) : SetCoverInstance root edges t := by
  refine ⟨(fun _ _ => hst root hr), ?_⟩
  intro _ e he
  obtain ⟨x, hx, hsx⟩ := h.2 hr e he
  exact ⟨x, hx, hst x hsx⟩

end Batch

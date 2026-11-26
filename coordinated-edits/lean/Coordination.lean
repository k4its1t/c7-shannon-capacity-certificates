import Lean

namespace Coordination

/-- Confusability in the seven-cycle, including equality. -/
def near (a b : Fin 7) : Prop :=
  a = b ∨ (a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val
instance (a b : Fin 7) : Decidable (near a b) := by unfold near; infer_instance

inductive Literal where
  | negative | positive | absent

def mobile : Bool → Fin 7 | false => 0 | true => 2
def marker : Literal → Fin 7 | .negative => 2 | .positive => 0 | .absent => 1
def holds : Literal → Bool → Prop
  | .negative, b => b = false
  | .positive, b => b = true
  | .absent, _ => False

theorem marker_correct (l : Literal) (b : Bool) :
    (¬ near (mobile b) (marker l)) ↔ holds l b := by
  cases l <;> cases b <;> unfold holds <;> decide

def tag : Bool → Fin 7 | false => 6 | true => 1
theorem anchor_near (b : Bool) : near 0 (tag b) := by cases b <;> decide
theorem tags_separate (b c : Bool) (h : b ≠ c) : ¬ near (tag b) (tag c) := by
  cases b <;> cases c <;> first | exact False.elim (h rfl) | decide

/-- Assemble the coordinate checks for all fixed rows and their identifiers. -/
theorem encoding_correct {I J K : Type} (clauses : J → I → Literal)
    (tags : J → K → Bool) (x : I → Bool) :
    (∀ j, (∃ i, ¬ near (mobile (x i)) (marker (clauses j i))) ∨
          (∃ k, ¬ near 0 (tag (tags j k)))) ↔
    (∀ j, ∃ i, holds (clauses j i) (x i)) := by
  constructor
  · intro legal j
    rcases legal j with ⟨i, hi⟩ | ⟨k,hk⟩
    · exact ⟨i, (marker_correct _ _).mp hi⟩
    · exact False.elim (hk (anchor_near _))
  · intro sat j
    obtain ⟨i, hi⟩ := sat j
    exact Or.inl ⟨i,(marker_correct _ _).mpr hi⟩

theorem fixed_rows_separate {J K : Type} (tags : J → K → Bool)
    (different : ∀ j l, j ≠ l → ∃ k, tags j k ≠ tags l k)
    (j l : J) (h : j ≠ l) : ∃ k, ¬ near (tag (tags j k)) (tag (tags l k)) := by
  obtain ⟨k, hk⟩ := different j l h
  exact ⟨k,tags_separate _ _ hk⟩

/-- Two mixed clauses enforce the middle element at strictly intermediate rank. -/
theorem prefix_betweenness (a b c : Nat) (ab : a ≠ b) (bc : b ≠ c) :
    (∀ k : Nat, ((b ≤ k → a ≤ k ∨ c ≤ k) ∧ ((a ≤ k ∧ c ≤ k) → b ≤ k))) ↔
    ((a < b ∧ b < c) ∨ (c < b ∧ b < a)) := by
  constructor
  · intro h
    have h1 := (h b).1 (Nat.le_refl b)
    have h2 := (h (max a c)).2 ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
    omega
  · intro h k
    omega

/-- Implications on a strongly connected successor relation force all or none. -/
theorem all_or_none {I : Type} (next : I → I) (X : I → Prop)
    (closed : ∀ i, X i → X (next i))
    (cyclic : ∀ i j, ∀ P : I → Prop, P i → (∀ x, P x → P (next x)) → P j) :
    (∀ i, ¬ X i) ∨ (∀ i, X i) := by
  rcases Classical.em (∃ i, X i) with h | h
  · obtain ⟨i,hi⟩ := h
    exact Or.inr (fun j => cyclic i j X hi closed)
  · exact Or.inl (fun i hi => h ⟨i, hi⟩)

end Coordination

import Lean

namespace FactorDomain

def Confusable {U : Type} (near : U → U → Prop) (A B : U → Prop) : Prop :=
  ∃ x y, A x ∧ B y ∧ near x y

def UnseparatedElsewhere {U ι : Type} (near : U → U → Prop)
    (t : ι) (base fixed : ι → U → Prop) : Prop :=
  ∀ i, i ≠ t → Confusable near (base i) (fixed i)

/-- The factors at the fixed rows that can separate only in coordinate `t`
    determine exactly the forbidden neighborhood for the replacement. -/
theorem replacement_iff {U ι ρ : Type} [DecidableEq ι]
    (near : U → U → Prop) (t : ι) (base : ι → U → Prop)
    (fixed : ρ → ι → U → Prop) (replacement : U → Prop) :
    (∀ r, ∃ i, ¬ Confusable near (if i = t then replacement else base i) (fixed r i)) ↔
    (∀ x, replacement x → ∀ r, UnseparatedElsewhere near t base (fixed r) →
       ∀ y, fixed r t y → ¬ near x y) := by
  constructor
  · intro good x hx r elsewhere y hy hxy
    obtain ⟨i, hi⟩ := good r
    cases Classical.em (i = t) with
    | inl eq =>
      subst i
      simp only [if_pos rfl] at hi
      exact hi ⟨x, y, hx, hy, hxy⟩
    | inr ne =>
      simp only [if_neg ne] at hi
      exact hi (elsewhere i ne)
  · intro avoids r
    cases Classical.em (∃ i, i ≠ t ∧ ¬ Confusable near (base i) (fixed r i)) with
    | inl separated =>
      obtain ⟨i, ne, hi⟩ := separated
      exact ⟨i, by simpa only [if_neg ne] using hi⟩
    | inr cannotSeparate =>
      have needed : UnseparatedElsewhere near t base (fixed r) := by
        intro i ne
        cases Classical.em (Confusable near (base i) (fixed r i)) with
        | inl close => exact close
        | inr far => exact False.elim (cannotSeparate ⟨i, ne, far⟩)
      refine ⟨t, ?_⟩
      simp only [if_pos rfl]
      intro h
      obtain ⟨x, y, hx, hy, hxy⟩ := h
      exact avoids x hx r needed y hy hxy

end FactorDomain

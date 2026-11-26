import C7.Data
namespace C7
def tripleSum (ws : List (List Nat)) (x y z : Seven) :=
  ws.foldr (fun w acc => entry x w[0]! * entry y w[1]! * entry z w[2]! + acc) (0:Int)
def fromRule (x y z : Seven) : Seven :=
  ⟨tripleSum ruleWords[0]! x y z,tripleSum ruleWords[1]! x y z,
   tripleSum ruleWords[2]! x y z,tripleSum ruleWords[3]! x y z,
   tripleSum ruleWords[4]! x y z,tripleSum ruleWords[5]! x y z,tripleSum ruleWords[6]! x y z⟩

theorem s3_word_identity (x y z : Seven) : fromRule x y z = s3 x y z := by
  change (⟨x.b * y.b * z.b + (x.b * y.h * z.a + (x.n * y.a * z.v + (x.n * y.d * z.h + (x.n * y.v * z.d + (x.a * y.b * z.h + (x.a * y.h * z.n + (x.a * y.h * z.d + (x.d * y.b * z.v + (x.d * y.v * z.n + (x.d * y.v * z.d + (x.h * y.n * z.d + (x.h * y.d * z.n + (x.h * y.d * z.d + (x.v * y.n * z.a + (x.v * y.a * z.b + (x.v * y.d * z.a + (0))))))))))))))))),
   x.b * y.v * z.d + (x.n * y.n * z.n + (x.n * y.v * z.a + (x.a * y.n * z.h + (x.a * y.d * z.h + (x.a * y.h * z.n + (x.d * y.n * z.v + (x.d * y.d * z.h + (x.d * y.h * z.n + (x.h * y.v * z.d + (0)))))))))),
   x.n * y.b * z.a + (x.n * y.a * z.n + (x.a * y.b * z.b + (x.a * y.a * z.v + (x.a * y.h * z.a + (0))))),
   x.n * y.b * z.d + (x.n * y.d * z.n + (x.d * y.b * z.b + (x.d * y.a * z.v + (x.d * y.h * z.a + (0))))),
   0,
   x.n * y.n * z.h + (x.n * y.h * z.n + (x.h * y.n * z.n + (x.h * y.v * z.v + (0)))),
   x.n * y.n * z.v + (x.n * y.v * z.n + (x.v * y.n * z.n + (x.v * y.v * z.v + (0))))⟩ : Seven) = s3 x y z
  simp only [s3,Int.add_assoc,Int.add_zero]

/-- Separation of products of representatives given a coordinate separating their families. -/
theorem product_separation {A : Type} {B : Type} (confusable : A → A → Prop)
    (family : Nat → B → A → Prop) (apart : B → B → Prop)
    (hsep : ∀ i p q x y, apart p q → family i p x → family i q y → ¬ confusable x y)
    {u v : Nat → B} {x y : Nat → A} {d : Nat}
    (hword : ∃ i < d, apart (u i) (v i))
    (hx : ∀ i < d, family i (u i) (x i)) (hy : ∀ i < d, family i (v i) (y i)) :
    ¬ (∀ i < d, confusable (x i) (y i)) := by
  obtain ⟨i,hi,hab⟩ := hword
  intro hc
  exact hsep i _ _ _ _ hab (hx i hi) (hy i hi) (hc i hi)
end C7

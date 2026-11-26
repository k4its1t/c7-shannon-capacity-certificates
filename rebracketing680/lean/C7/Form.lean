import C7.Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace C7
def weights (y z t : Vec) : Vec :=
  ⟨y.b * z.b * t.b + y.n * z.h * t.b + y.a * z.h * t.b + y.d * z.h * t.b + y.h * z.n * t.b + y.h * z.d * t.b + y.h * z.a * t.b,
   y.b * z.b * t.h + y.n * z.h * t.h + y.a * z.h * t.h + y.d * z.h * t.h + y.h * z.n * t.h + y.h * z.a * t.h + y.h * z.d * t.h,
   y.b * z.b * t.h + y.n * z.h * t.h + y.a * z.h * t.h + y.d * z.h * t.h + y.h * z.a * t.h + y.h * z.n * t.h + y.h * z.d * t.h,
   y.b * z.b * t.h + y.n * z.h * t.h + y.a * z.h * t.h + y.d * z.h * t.h + y.h * z.n * t.h + y.h * z.a * t.h + y.h * z.d * t.h,
   y.a * z.h * t.d + y.b * z.b * t.a + y.n * z.h * t.d + y.d * z.h * t.d + y.a * z.h * t.n + y.d * z.h * t.n + y.h * z.a * t.n + y.h * z.n * t.n + y.h * z.n * t.d + y.h * z.d * t.d + y.h * z.d * t.n + y.h * z.a * t.d + y.n * z.h * t.n + y.b * z.b * t.n + y.b * z.b * t.d + y.d * z.h * t.a + y.n * z.h * t.a + y.a * z.h * t.a + y.h * z.a * t.a + y.h * z.d * t.a + y.h * z.n * t.a⟩
def form (x y z t : Vec) : Int := dot x (weights y z t)
def sumWords (words : List (List Nat)) (x y z t : Seven) : Int :=
  words.foldr (fun w acc => entry x w[0]! * entry y w[1]! * entry z w[2]! * entry t w[3]! + acc) 0

theorem word_identity (x y z t : Vec) :
    sumWords codeWords (lift x) (lift y) (lift z) (lift t) = form x y z t := by
  change x.b * y.b * z.b * t.b + (x.b * y.n * z.h * t.b + (x.b * y.a * z.h * t.b + (x.b * y.d * z.h * t.b + (x.b * y.h * z.n * t.b + (x.b * y.h * z.d * t.b + (x.b * y.h * z.a * t.b + (x.n * y.b * z.b * t.h + (x.n * y.n * z.h * t.h + (x.n * y.a * z.h * t.h + (x.n * y.d * z.h * t.h + (x.n * y.h * z.n * t.h + (x.n * y.h * z.a * t.h + (x.n * y.h * z.d * t.h + (x.a * y.b * z.b * t.h + (x.a * y.n * z.h * t.h + (x.a * y.a * z.h * t.h + (x.a * y.d * z.h * t.h + (x.a * y.h * z.a * t.h + (x.a * y.h * z.n * t.h + (x.a * y.h * z.d * t.h + (x.d * y.b * z.b * t.h + (x.d * y.n * z.h * t.h + (x.d * y.a * z.h * t.h + (x.d * y.d * z.h * t.h + (x.d * y.h * z.n * t.h + (x.d * y.h * z.a * t.h + (x.d * y.h * z.d * t.h + (x.h * y.a * z.h * t.d + (x.h * y.b * z.b * t.a + (x.h * y.n * z.h * t.d + (x.h * y.d * z.h * t.d + (x.h * y.a * z.h * t.n + (x.h * y.d * z.h * t.n + (x.h * y.h * z.a * t.n + (x.h * y.h * z.n * t.n + (x.h * y.h * z.n * t.d + (x.h * y.h * z.d * t.d + (x.h * y.h * z.d * t.n + (x.h * y.h * z.a * t.d + (x.h * y.n * z.h * t.n + (x.h * y.b * z.b * t.n + (x.h * y.b * z.b * t.d + (x.h * y.d * z.h * t.a + (x.h * y.n * z.h * t.a + (x.h * y.a * z.h * t.a + (x.h * y.h * z.a * t.a + (x.h * y.h * z.d * t.a + (x.h * y.h * z.n * t.a + (0))))))))))))))))))))))))))))))))))))))))))))))))) = _
  simp only [form,dot,weights,Int.add_mul,Int.mul_add,Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add]
  ac_rfl

theorem exchange₁ (x y z t : Vec) : form x y z t = form y x t z := by
  simp only [form,dot,weights,Int.add_mul,Int.mul_add,Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add]
  ac_rfl
theorem exchange₂ (x y z t : Vec) : form x y z t = form z t x y := by
  simp only [form,dot,weights,Int.add_mul,Int.mul_add,Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add]
  ac_rfl
theorem exchange₃ (x y z t : Vec) : form x y z t = form t z y x := by
  simp only [form,dot,weights,Int.add_mul,Int.mul_add,Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add]
  ac_rfl
theorem lin₀ (y z t : Vec) : Linear (fun x => form x y z t) := linearDot _
theorem lin₁ (x z t : Vec) : Linear (fun y => form x y z t) := by
  rw [show (fun y => form x y z t) = (fun y => form y x t z) from funext (fun _ => exchange₁ _ _ _ _)]
  exact lin₀ _ _ _
theorem lin₂ (x y t : Vec) : Linear (fun z => form x y z t) := by
  rw [show (fun z => form x y z t) = (fun z => form z t x y) from funext (fun _ => exchange₂ _ _ _ _)]
  exact lin₀ _ _ _
theorem lin₃ (x y z : Vec) : Linear (fun t => form x y z t) := by
  rw [show (fun t => form x y z t) = (fun t => form t z y x) from funext (fun _ => exchange₃ _ _ _ _)]
  exact lin₀ _ _ _
end C7

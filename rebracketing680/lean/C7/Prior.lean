import C7.PriorData
import C7.Optimal
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace C7.Prior

abbrev Index := Fin 4096
def candidates := axes ++ rayLibrary.toList
def delta (i : Nat) := add (vec5 0) (neg (vec5 i))
def contextCheck (i : Nat) : Bool :=
  let r := vec5 i
  let (k,ts) := interpolate lo hi vertices r
  coverCheck vertices r k ts
def dirCheck (i : Nat) : Bool := i == 0 ||
  coverCheck candidates (delta i) 100000000 (buildDirection rayLibrary (delta i))
def tests : Bool := vertices.all (fun y => vertices.all (fun z => vertices.all (fun t =>
  let w := weights y z t
  candidates.all (fun r => decide (0 < dot r w)))))
theorem ctx_ok : below 4096 contextCheck = true := by native_decide
theorem dir_ok : below 4096 dirCheck = true := by native_decide
theorem vertex_ok : tests = true := by native_decide

theorem context_witness (i : Index) : Covered vertices (vec5 i) := coverSound (belowSound ctx_ok i.isLt)
theorem delta_witness (i : Index) (hn : i.val ≠ 0) : Covered candidates (delta i) := by
  have h := belowSound dir_ok i.isLt
  simp [dirCheck,hn] at h
  exact coverSound h

def F (i j k l : Index) := form (vec5 i) (vec5 j) (vec5 k) (vec5 l)
theorem strict (i j k l : Index) (hn : i.val ≠ 0) : F i j k l < F 0 j k l := by
  have pos : 0 < form (delta i) (vec5 j) (vec5 k) (vec5 l) := by
    apply delta_witness i hn _ (lin₀ _ _ _)
    intro r hr
    apply context_witness j _ (lin₁ _ _ _)
    intro y hy
    apply context_witness k _ (lin₂ _ _ _)
    intro z hz
    apply context_witness l _ (lin₃ _ _ _)
    intro t ht
    have h := vertex_ok
    simp only [tests,List.all_eq_true,decide_eq_true_eq] at h
    exact h y hy z hz t ht r hr
  have e : add (delta i) (vec5 i) = vec5 0 := by
    simp only [delta,add,neg,Int.add_assoc,Int.add_left_neg,Int.add_zero]
  have h := (lin₀ (vec5 j) (vec5 k) (vec5 l)).plus (delta i) (vec5 i)
  change form (add (delta i) (vec5 i)) _ _ _ = _ at h
  rw [e] at h
  change _ = form (delta i) _ _ _ + form (vec5 i) _ _ _ at h
  change form (vec5 i) _ _ _ < form (vec5 0) _ _ _
  omega

def penalty (i : Index) : Int := if i.val = 0 then 0 else 1
theorem stepp (i j k l : Index) : F i j k l + penalty i ≤ F 0 j k l := by
  by_cases h : i.val = 0
  · have e : i = (0 : Index) := Fin.ext h
    subst i
    simp [penalty]
  · have q := strict i j k l h
    simp [penalty,h]
    omega
theorem s₁ (i j k l : Index) : F i j k l = F j i l k := exchange₁ _ _ _ _
theorem s₂ (i j k l : Index) : F i j k l = F k l i j := exchange₂ _ _ _ _
theorem s₃ (i j k l : Index) : F i j k l = F l k j i := exchange₃ _ _ _ _
theorem deposited : F 0 0 0 0 = (publishedM : Int) := by native_decide
theorem vec_reduction : below 4096 (fun i => decide (vec7 i = lift (vec5 i))) = true := by native_decide
theorem terminal_optimum (i j k l : Index) :
    let M := sumWords codeWords (vec7 i) (vec7 j) (vec7 k) (vec7 l)
    M ≤ (publishedM : Int) ∧ (M = (publishedM : Int) ↔
       i.val = 0 ∧ j.val = 0 ∧ k.val = 0 ∧ l.val = 0) := by
  have red (x : Index) : vec7 x = lift (vec5 x) := of_decide_eq_true (belowSound vec_reduction x.isLt)
  dsimp only
  rw [red i,red j,red k,red l,word_identity]
  change F i j k l ≤ _ ∧ (F i j k l = _ ↔ _)
  have h1 := stepp i j k l
  have h2 := stepp j 0 l k
  rw [s₁ j 0, s₁ 0 0] at h2
  have h3 := stepp k l 0 0
  rw [s₂ k l, s₂ 0 l] at h3
  have h4 := stepp l 0 0 0
  have he : F l 0 0 0 = F 0 0 0 l := s₃ _ _ _ _
  rw [he] at h4
  have hM := deposited
  have nn (x : Index) : 0 ≤ penalty x := by unfold penalty; split <;> decide
  have hn1 := nn i; have hn2 := nn j; have hn3 := nn k; have hn4 := nn l
  constructor
  · omega
  constructor
  · intro hm
    have only0 (x : Index) (a : penalty x = 0) : x.val = 0 := by
      by_cases hz : x.val = 0
      · exact hz
      · simp [penalty,hz] at a
    exact ⟨only0 i (by omega),only0 j (by omega),only0 k (by omega),only0 l (by omega)⟩
  · rintro ⟨ei,ej,ek,el⟩
    have a : i = (0 : Index) := Fin.ext ei
    have b : j = (0 : Index) := Fin.ext ej
    have c : k = (0 : Index) := Fin.ext ek
    have d : l = (0 : Index) := Fin.ext el
    subst i; subst j; subst k; subst l
    exact deposited

theorem prior_larger : bestM < publishedM := by decide
theorem prior_root :
    3258839160955833304^680 ≤ publishedM * 10^(18*680) ∧
    publishedM * 10^(18*680) < 3258839160955833305^680 := by native_decide
end C7.Prior

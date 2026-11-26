import C7.Checks
namespace C7

abbrev Slot := Fin 16384
def clean (i : Slot) : Slot := if i.val = 0 then 0 else 8
def cost (i j k l : Slot) := form (row i) (row j) (row k) (row l)
def residual (i : Slot) : Int := if i.val = 0 ∨ i.val = 8 then 0 else 1

theorem step (i j k l : Slot) : cost i j k l + residual i ≤ cost (clean i) j k l := by
  by_cases h0 : i.val = 0
  · have h : i = (0 : Slot) := Fin.ext h0
    subst i
    simp [clean,residual]
  by_cases h8 : i.val = 8
  · have h : i = (8 : Slot) := Fin.ext h8
    subst i
    simp [clean,residual,h0,h8]
  have h := improvement i.isLt j.isLt k.isLt l.isLt h0 h8
  simp [clean,residual,h0,h8,cost,wStar] at *
  change form (row i.val) (row j.val) (row k.val) (row l.val) + 1 ≤ form (row 8) (row j.val) (row k.val) (row l.val)
  omega

theorem sym₁ (i j k l : Slot) : cost i j k l = cost j i l k := exchange₁ _ _ _ _
theorem sym₂ (i j k l : Slot) : cost i j k l = cost k l i j := exchange₂ _ _ _ _
theorem sym₃ (i j k l : Slot) : cost i j k l = cost l k j i := exchange₃ _ _ _ _

def pick (b : Bool) : Slot := if b then 8 else 0
def mask (i : Slot) : Bool := decide (i.val ≠ 0)
theorem pick_mask (i : Slot) : pick (mask i) = clean i := by
  by_cases h : i.val = 0 <;> simp [pick,mask,clean,h]

theorem sixteen (a b c d : Bool) :
    cost (pick a) (pick b) (pick c) (pick d) ≤ (bestM : Int) ∧
    (cost (pick a) (pick b) (pick c) (pick d) = (bestM : Int) ↔
        a = true ∧ b = true ∧ c = true ∧ d = true) := by
  have h : ∀ aa bb cc dd : Bool,
    cost (pick aa) (pick bb) (pick cc) (pick dd) ≤ (bestM : Int) ∧
    (cost (pick aa) (pick bb) (pick cc) (pick dd) = (bestM : Int) ↔
      aa = true ∧ bb = true ∧ cc = true ∧ dd = true) := by native_decide
  exact h a b c d

theorem optimum (i j k l : Slot) :
    cost i j k l ≤ (bestM : Int) ∧
    (cost i j k l = (bestM : Int) ↔ i.val = 8 ∧ j.val = 8 ∧ k.val = 8 ∧ l.val = 8) := by
  have h1 := step i j k l
  have h2 := step j (clean i) l k
  rw [sym₁ j, sym₁ (clean j)] at h2
  have h3 := step k l (clean i) (clean j)
  rw [sym₂ k, sym₂ (clean k)] at h3
  have h4 := step l (clean k) (clean j) (clean i)
  rw [sym₃ l, sym₃ (clean l)] at h4
  have ⟨upper,eqv⟩ := sixteen (mask i) (mask j) (mask k) (mask l)
  simp only [pick_mask] at upper eqv
  have hn (x : Slot) : 0 ≤ residual x := by unfold residual; split <;> decide
  have ni := hn i; have nj := hn j; have nk := hn k; have nl := hn l
  constructor
  · omega
  constructor
  · intro heq
    have hcl : cost (clean i) (clean j) (clean k) (clean l) = (bestM : Int) := by omega
    obtain ⟨mi,mj,mk,ml⟩ := eqv.mp hcl
    have single (x : Slot) (hm : mask x = true) (hr : residual x = 0) : x.val = 8 := by
      simp [mask] at hm
      by_cases h : x.val = 8
      · exact h
      · simp [residual,hm,h] at hr
    exact ⟨single i mi (by omega),single j mj (by omega),single k mk (by omega),single l ml (by omega)⟩
  · rintro ⟨hi,hj,hk,hl⟩
    have ei : i = (8 : Slot) := Fin.ext hi
    have ej : j = (8 : Slot) := Fin.ext hj
    have ek : k = (8 : Slot) := Fin.ext hk
    have el : l = (8 : Slot) := Fin.ext hl
    subst i; subst j; subst k; subst l
    exact (sixteen true true true true).2.mpr ⟨rfl,rfl,rfl,rfl⟩

theorem reduction_all : below 16384 (fun i => decide (raw i = lift (row i))) = true := by native_decide

/-- Terminal word sum on the uncompressed seven-label data, for every legal slot assignment. -/
theorem terminal_optimum (i j k l : Slot) :
    let M := sumWords codeWords (raw i) (raw j) (raw k) (raw l)
    M ≤ (bestM : Int) ∧ (M = (bestM : Int) ↔
       i.val = 8 ∧ j.val = 8 ∧ k.val = 8 ∧ l.val = 8) := by
  have red (x : Slot) : raw x = lift (row x) := of_decide_eq_true (belowSound reduction_all x.isLt)
  dsimp only
  rw [red i,red j,red k,red l,word_identity]
  exact optimum i j k l

theorem reference_size : cost 0 0 0 0 = (baseM : Int) := by native_decide
theorem strict_gain : baseM < bestM := by decide
theorem block_length : 4 * (35 + 75 + 60) = 680 := by decide
theorem library_size : (8*8*8*4*8)^4 = (2:Nat)^56 := by decide
theorem root_interval :
    3258838710861247064^680 ≤ bestM * 10^(18*680) ∧
    bestM * 10^(18*680) < 3258838710861247065^680 := by native_decide
end C7

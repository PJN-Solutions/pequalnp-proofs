import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.FinCases
import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_124299__k15_aux
def packWord (hi lo : Nat) := (hi <<< 72) ||| lo
namespace BaseCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def nP : ℕ := 150
def fullM : ℕ := 2 ^ nP - 1
def allM : ℕ := 2 ^ (nP + nP) - 1
def sp0 (x : ℕ) : ℕ := Nat.land (Nat.land x fullM) (Nat.xor (Nat.shiftRight x nP) fullM)
def sp1 (x : ℕ) : ℕ := Nat.xor (Nat.land x fullM) (Nat.shiftRight x nP)
def sp (d : Bool) (x : ℕ) : ℕ := Bool.rec (sp0 x) (sp1 x) d
def negN (x : ℕ) : ℕ := Nat.xor x allM
def opsN (a b : ℕ) : List ℕ := [Nat.land a b, Nat.lor a b]
def memN (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Bool.rec (memN x ys) true (Nat.beq x y)
def cutN (d : Bool) : List ℕ → ℕ
  | [] => 0
  | w :: ws => Nat.lor (sp d w) (cutN d ws)
def cutFull (d : Bool) (ws : List ℕ) : Bool := Nat.beq (cutN d ws) fullM
def isGoal : List ℕ → Bool
  | [x] => Nat.beq x fullM
  | _ => false
def isProper (z : ℕ) : Bool :=
  Bool.rec (Bool.rec true false (Nat.beq z allM)) false (Nat.beq z 0)
def revK {α : Type} : List α → List α → List α
  | [], acc => acc
  | a :: l, acc => revK l (a :: acc)
def forceN {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x
def candPair (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (z : ℕ) (t0 : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  forceN z fun z =>
    Bool.rec t0
      (Bool.rec
        (Bool.rec t0
          (Bool.rec
            (let sz := sp d z
             let c0 := Nat.lor sz base
             let t1 := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq c0 fullM)
             Bool.rec
               (let e1 := Nat.pred e
                let sa := sp d a
                let sb := sp d b
                let t2 := Bool.rec t1 ((e1, z :: a :: rest) :: t1) (Nat.beq (Nat.lor c0 sa) fullM)
                let t3 := Bool.rec t2 ((e1, z :: b :: rest) :: t2) (Nat.beq (Nat.lor c0 sb) fullM)
                Bool.rec
                  (Bool.rec t3 ((Nat.pred e1, z :: a :: b :: rest) :: t3)
                    (Nat.beq (Nat.lor (Nat.lor c0 sa) sb) fullM))
                  t3 (Nat.beq e1 0))
               t1 (Nat.beq e 0))
            t0 (memN z ws))
          (isProper z))
        t0 (Nat.beq z 0))
      (Nat.ble thr z)
def emitPair (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a b : ℕ) (base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  candPair d e thr ws a b base rest (Nat.land a b) (candPair d e thr ws a b base rest (Nat.lor a b) tail)
def innerK (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a : ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | b :: post, acc, pre, tail =>
    let rest := revK pre post
    let base := Nat.lor acc (cutN d post)
    emitPair d e thr ws a b base rest
      (innerK d e thr ws a post (Nat.lor acc (sp d b)) (b :: pre) tail)
def outerK (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | a :: post, acc, pre, tail =>
    innerK d e thr ws a post acc pre
      (outerK d e thr ws post (Nat.lor acc (sp d a)) (a :: pre) tail)
def emitUn (d' : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a : ℕ) (base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  forceN (negN a) fun z =>
    Bool.rec tail
      (Bool.rec
        (Bool.rec tail
          (Bool.rec
            (let sz := sp d' z
             let c0 := Nat.lor sz base
             let t1 := Bool.rec tail ((e, z :: rest) :: tail) (Nat.beq c0 fullM)
             Bool.rec
               (let e1 := Nat.pred e
                Bool.rec t1 ((e1, z :: a :: rest) :: t1) (Nat.beq (Nat.lor c0 (sp d' a)) fullM))
               t1 (Nat.beq e 0))
            tail (memN z ws))
          (isProper z))
        tail (Nat.beq z 0))
      (Nat.ble thr z)
def unaryK (d' : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | a :: post, acc, pre, tail =>
    let rest := revK pre post
    let base := Nat.lor acc (cutN d' post)
    emitUn d' e thr ws a base rest
      (unaryK d' e thr ws post (Nat.lor acc (sp d' a)) (a :: pre) tail)
def kidsBin (d : Bool) (e : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | h :: tl =>
    innerK d e 0 (h :: tl) h tl 0 [] (outerK d e h (h :: tl) tl (sp d h) [h] [])
def kidsBinRoot (d : Bool) (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  outerK d e 0 ws ws 0 [] []
def kidsUn (d' : Bool) (e : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | h :: tl =>
    emitUn d' e 0 (h :: tl) h (cutN d' tl) tl
      (unaryK d' e h (h :: tl) tl (sp d' h) [h] [])
def kidsUnRoot (d' : Bool) (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  unaryK d' e 0 ws ws 0 [] []
def anyK (f : ℕ → List ℕ → Bool) : List (ℕ × List ℕ) → Bool
  | [] => false
  | d :: ds => Bool.rec (anyK f ds) true (f d.1 d.2)
theorem bounded_fullM : Nat.land fullM allM = fullM := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((2 ^ nP - 1) &&& (2 ^ (nP + nP) - 1)).testBit i = (2 ^ nP - 1).testBit i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h : i < nP
  · have h2 : i < nP + nP := by omega
    simp [h, h2]
  · simp [h]
def Bounded (x : ℕ) : Prop := Nat.land x allM = x
theorem bounded_testBit_ge {x i : ℕ} (hb : Bounded x) (hi : nP + nP ≤ i) : x.testBit i = false := by
  have h := congrArg (fun n => n.testBit i) hb
  change (x &&& (2 ^ (nP + nP) - 1)).testBit i = x.testBit i at h
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h
  have hlt : ¬ (i < nP + nP) := by omega
  simp [hlt] at h
  exact h
theorem bounded_zero : Bounded 0 := by simp [Bounded]
theorem bounded_allM : Bounded allM := by simp [Bounded]
theorem bounded_and {a b : ℕ} (ha : Bounded a) : Bounded (Nat.land a b) := by
  unfold Bounded at ha ⊢
  change a &&& allM = a at ha
  change (a &&& b) &&& allM = a &&& b
  rw [Nat.and_comm a b, Nat.and_assoc, ha, Nat.and_comm]
theorem bounded_or {a b : ℕ} (ha : Bounded a) (hb : Bounded b) : Bounded (Nat.lor a b) := by
  unfold Bounded at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun n => n.testBit i) ha
  have h2 := congrArg (fun n => n.testBit i) hb
  change ((a ||| b) &&& allM).testBit i = (a ||| b).testBit i
  change (a &&& allM).testBit i = a.testBit i at h1
  change (b &&& allM).testBit i = b.testBit i at h2
  rw [Nat.testBit_and, Nat.testBit_or]
  rw [Nat.testBit_and] at h1 h2
  cases hA : allM.testBit i <;> rw [hA] at h1 h2 <;> simp_all
theorem bounded_negN {a : ℕ} (ha : Bounded a) : Bounded (negN a) := by
  unfold Bounded at ha ⊢
  unfold negN
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun n => n.testBit i) ha
  change ((a ^^^ allM) &&& allM).testBit i = (a ^^^ allM).testBit i
  change (a &&& allM).testBit i = a.testBit i at h1
  rw [Nat.testBit_and, Nat.testBit_xor]
  rw [Nat.testBit_and] at h1
  cases hA : allM.testBit i <;> rw [hA] at h1 <;> simp_all
theorem allM_and_of {x : ℕ} (hx : Bounded x) : Nat.land allM x = x := by
  change allM &&& x = x; rw [Nat.and_comm]; exact hx
theorem and_allM_of {x : ℕ} (hx : Bounded x) : Nat.land x allM = x := hx
theorem allM_or_of {x : ℕ} (hx : Bounded x) : Nat.lor allM x = allM := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun n => n.testBit i) hx
  change (allM ||| x).testBit i = allM.testBit i
  change (x &&& allM).testBit i = x.testBit i at h
  rw [Nat.testBit_or]; rw [Nat.testBit_and] at h
  cases hA : allM.testBit i <;> rw [hA] at h <;> simp_all
theorem or_allM_of {x : ℕ} (hx : Bounded x) : Nat.lor x allM = allM := by
  change x ||| allM = allM; rw [Nat.or_comm]; exact allM_or_of hx
theorem negN_zero : negN 0 = allM := by simp [negN]
theorem negN_allM : negN allM = 0 := by simp [negN]
theorem isProper_of {z : ℕ} (h0 : z ≠ 0) (h1 : z ≠ allM) : isProper z = true := by
  unfold isProper
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) h0
  have b1 : Nat.beq z allM = false := by
    cases h : Nat.beq z allM
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) h1
  rw [b0, b1]
theorem sp0_bit (x i : ℕ) : (sp0 x).testBit i = (decide (i < nP) && x.testBit i && !x.testBit (nP + i)) := by
  change ((x &&& (2 ^ nP - 1)) &&& ((x >>> nP) ^^^ (2 ^ nP - 1))).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  cases decide (i < nP) <;> cases x.testBit i <;> cases x.testBit (nP + i) <;> rfl
theorem sp1_bit {x : ℕ} (hx : Bounded x) (i : ℕ) :
    (sp1 x).testBit i = (decide (i < nP) && (x.testBit i != x.testBit (nP + i))) := by
  change ((x &&& (2 ^ nP - 1)) ^^^ (x >>> nP)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hi : i < nP
  · simp [hi]
  · have hge : x.testBit (nP + i) = false := bounded_testBit_ge hx (by omega)
    simp [hi, hge]
theorem sp_bit {x : ℕ} (hx : Bounded x) (d : Bool) (i : ℕ) (hi : i < nP) :
    (sp d x).testBit i = (if d = true then (x.testBit i != x.testBit (nP + i)) else (x.testBit i && !x.testBit (nP + i))) := by
  cases d
  · simp [sp, sp0_bit, hi]
  · simp [sp, sp1_bit hx, hi]
theorem sp_bit_ge {x : ℕ} (hx : Bounded x) (d : Bool) (i : ℕ) (hi : ¬ (i < nP)) :
    (sp d x).testBit i = false := by
  cases d
  · simp [sp, sp0_bit, hi]
  · simp [sp, sp1_bit hx, hi]
theorem ops_sep (d : Bool) (i : ℕ) (hi : i < nP) (a b z : ℕ) (ha : Bounded a) (hb : Bounded b)
    (hz : z ∈ opsN a b) (h : (sp d z).testBit i = true) :
    (sp d a).testBit i = true ∨ (sp d b).testBit i = true := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · have hzB : Bounded (Nat.land a b) := bounded_and ha
    rw [sp_bit hzB d i hi] at h
    rw [sp_bit ha d i hi, sp_bit hb d i hi]
    change (if d = true then (a &&& b).testBit i != (a &&& b).testBit (nP + i)
      else (a &&& b).testBit i && !(a &&& b).testBit (nP + i)) = true at h
    cases d
    · simp only [Nat.testBit_and, Bool.false_eq_true, ite_false] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
    · simp only [Nat.testBit_and, ite_true] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
  · have hzB : Bounded (Nat.lor a b) := bounded_or ha hb
    rw [sp_bit hzB d i hi] at h
    rw [sp_bit ha d i hi, sp_bit hb d i hi]
    change (if d = true then (a ||| b).testBit i != (a ||| b).testBit (nP + i)
      else (a ||| b).testBit i && !(a ||| b).testBit (nP + i)) = true at h
    cases d
    · simp only [Nat.testBit_or, Bool.false_eq_true, ite_false] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
    · simp only [Nat.testBit_or, ite_true] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
theorem un_sep (d' : Bool) (i : ℕ) (hi : i < nP) (a : ℕ) (ha : Bounded a)
    (h : (sp d' (negN a)).testBit i = true) : (sp true a).testBit i = true := by
  have hzB : Bounded (negN a) := bounded_negN ha
  rw [sp_bit hzB d' i hi] at h
  rw [sp_bit ha true i hi]
  have hn1 : (negN a).testBit i = !a.testBit i := by
    change (a ^^^ (2 ^ (nP + nP) - 1)).testBit i = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have : i < nP + nP := by omega
    simp [this]
  have hn2 : (negN a).testBit (nP + i) = !a.testBit (nP + i) := by
    change (a ^^^ (2 ^ (nP + nP) - 1)).testBit (nP + i) = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have : nP + i < nP + nP := by omega
    simp [this]
  rw [hn1, hn2] at h
  cases d' <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;> simp_all
theorem sp_weaken (d' : Bool) (i : ℕ) (hi : i < nP) (a : ℕ) (ha : Bounded a)
    (h : (sp d' a).testBit i = true) : (sp true a).testBit i = true := by
  rw [sp_bit ha d' i hi] at h
  rw [sp_bit ha true i hi]
  cases d' <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;> simp_all
theorem cutN_bit (d : Bool) (l : List ℕ) (i : ℕ) :
    (cutN d l).testBit i = true ↔ ∃ w ∈ l, (sp d w).testBit i = true := by
  induction l with
  | nil => simp [show cutN d [] = 0 from rfl]
  | cons w ws ih =>
    change (sp d w ||| cutN d ws).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp
theorem cutN_ge (d : Bool) (l : List ℕ) (hl : ∀ w ∈ l, Bounded w) (i : ℕ) (hi : ¬ (i < nP)) :
    (cutN d l).testBit i = false := by
  induction l with
  | nil => simp [cutN]
  | cons w ws ih =>
    change (sp d w ||| cutN d ws).testBit i = false
    rw [Nat.testBit_or, sp_bit_ge (hl w (by simp)) d i hi, ih (fun x hx => hl x (by simp [hx]))]; rfl
theorem cutFull_of (d : Bool) (l : List ℕ) (hl : ∀ w ∈ l, Bounded w)
    (h : ∀ i < nP, ∃ w ∈ l, (sp d w).testBit i = true) : cutFull d l = true := by
  unfold cutFull; rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  change (cutN d l).testBit i = (2 ^ nP - 1).testBit i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < nP
  · simp [hi, (cutN_bit d l i).mpr (h i hi)]
  · simp [hi, cutN_ge d l hl i hi]
theorem memN_false (x : ℕ) : ∀ l : List ℕ, x ∉ l → memN x l = false
  | [], _ => rfl
  | y :: ys, h => by
    change Bool.rec (memN x ys) true (Nat.beq x y) = false
    have hne : Nat.beq x y = false := by
      cases hb : Nat.beq x y
      · rfl
      · exact absurd (List.mem_cons.mpr (Or.inl (Nat.eq_of_beq_eq_true hb))) h
    rw [hne]; exact memN_false x ys (fun hm => h (List.mem_cons_of_mem _ hm))
theorem revK_eq {α : Type} : ∀ l acc : List α, revK l acc = l.reverse ++ acc
  | [], acc => rfl
  | a :: l, acc => by change revK l (a :: acc) = _; rw [revK_eq l (a :: acc)]; simp
theorem opsN_comm (a b z : ℕ) (h : z ∈ opsN a b) : z ∈ opsN b a := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl
  · exact Or.inl (Nat.and_comm a b)
  · exact Or.inr (Nat.or_comm a b)
theorem forceN_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceN x f = f x := by
  cases x <;> rfl
def accOK (d : Bool) (acc : ℕ) (pre : List ℕ) : Prop := acc = cutN d pre
theorem accOK_nil (d : Bool) : accOK d 0 [] := rfl
theorem accOK_cons {d : Bool} {acc : ℕ} {pre : List ℕ} (h : accOK d acc pre) (x : ℕ) :
    accOK d (Nat.lor acc (sp d x)) (x :: pre) := by
  unfold accOK at h ⊢; rw [h]; change cutN d pre ||| sp d x = sp d x ||| cutN d pre
  exact Nat.or_comm _ _
def goodKidBin (e z x y : ℕ) (ws : List ℕ) (kx ky : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ,
    c = (e - kx.toNat - ky.toNat, z :: kept) ∧
    kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) ∧
    kept.length + 2 = ws.length + kx.toNat + ky.toNat
def goodKidUn (e z x : ℕ) (ws : List ℕ) (kx : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ,
    c = (e - kx.toNat, z :: kept) ∧
    kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) ∧
    kept.length + 1 = ws.length + kx.toNat
theorem goodKidBin_swap {e z x y : ℕ} {ws : List ℕ} {kx ky : Bool} {c : ℕ × List ℕ}
    (h : goodKidBin e z y x ws ky kx c) : goodKidBin e z x y ws kx ky c := by
  obtain ⟨kept, hc, hnd, hmem, hlen⟩ := h
  refine ⟨kept, ?_, hnd, fun v => ?_, by omega⟩
  · rw [hc]; congr 1; omega
  · rw [hmem]; tauto
theorem candPair_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (z : ℕ) (t0 : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (ht : c ∈ t0) :
    c ∈ candPair d e thr ws a b base rest z t0 := by
  unfold candPair; rw [forceN_eq]
  cases Nat.ble thr z; · exact ht
  cases Nat.beq z 0; swap; · exact ht
  cases isProper z; · exact ht
  cases memN z ws; swap; · exact ht
  dsimp only
  set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
  have m1 : c ∈ t1 := by
    dsimp only [t1]
    cases Nat.beq (Nat.lor (sp d z) base) fullM; exact ht; exact List.mem_cons_of_mem _ ht
  cases Nat.beq e 0; swap; · exact m1
  dsimp only
  set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
  have m2 : c ∈ t2 := by
    dsimp only [t2]
    cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM; exact m1; exact List.mem_cons_of_mem _ m1
  set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
  have m3 : c ∈ t3 := by
    dsimp only [t3]
    cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact m2; exact List.mem_cons_of_mem _ m2
  cases Nat.beq (Nat.pred e) 0; swap; · exact m3
  cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact m3; exact List.mem_cons_of_mem _ m3
theorem emitPair_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (hc : c ∈ tail) :
    c ∈ emitPair d e thr ws a b base rest tail :=
  candPair_mono _ _ _ _ _ _ _ _ _ _ (candPair_mono _ _ _ _ _ _ _ _ _ _ hc)
theorem emitPair_hit (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b z : ℕ) (rest : List ℕ)
    (ka kb : Bool) (tail : List (ℕ × List ℕ))
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN a b) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hperm : (a :: b :: rest).Perm ws)
    (hbase : base = cutN d rest) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ i < nP, (sp d z).testBit i = true ∨ (cutN d rest).testBit i = true ∨
      (ka = true ∧ (sp d a).testBit i = true) ∨ (kb = true ∧ (sp d b).testBit i = true)) :
    ∃ c, goodKidBin e z a b ws ka kb c ∧ c ∈ emitPair d e thr ws a b base rest tail := by
  have habr : (a :: b :: rest).Nodup := hperm.nodup_iff.mpr hnd
  have hab : a ≠ b := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
  have haR : a ∉ rest := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
  have hbR : b ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
  have hrnd : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
  have hlen : rest.length + 2 = ws.length := by simpa using hperm.length_eq
  have hmemR : ∀ v, v ∈ rest ↔ v ∈ ws ∧ v ≠ a ∧ v ≠ b := by
    intro v; constructor
    · intro hv; exact ⟨hperm.subset (by simp [hv]), fun e => haR (e ▸ hv), fun e => hbR (e ▸ hv)⟩
    · rintro ⟨hv, h1, h2⟩
      have := hperm.mem_iff.mpr hv; simp [h1, h2] at this; exact this
  have hrB : ∀ u ∈ rest, Bounded u := fun u hu => hwB u (hperm.subset (by simp [hu]))
  have haB : Bounded a := hwB a (hperm.subset (by simp))
  have hbB : Bounded b := hwB b (hperm.subset (by simp))
  have hble : Nat.ble thr z = true := Nat.ble_eq_true_of_le hthr
  have hz0 : Nat.beq z 0 = false := by
    cases hb : Nat.beq z 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hprop.1
  have hpr : isProper z = true := isProper_of hprop.1 hprop.2
  have hmemf : memN z ws = false := memN_false z ws hfresh
  have hitCand : ∀ t0 : List (ℕ × List ℕ),
      ∃ c, goodKidBin e z a b ws ka kb c ∧ c ∈ candPair d e thr ws a b base rest z t0 := by
    intro t0
    unfold candPair
    rw [forceN_eq, hble, hz0, hpr, hmemf]
    dsimp only
    have mkEq : ∀ (x : ℕ), (∀ i < nP, x.testBit i = true) → (∀ i, ¬ (i < nP) → x.testBit i = false) →
        Nat.beq x fullM = true := by
      intro x ht hf; rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro i
      change x.testBit i = (2 ^ nP - 1).testBit i; rw [Nat.testBit_two_pow_sub_one]
      by_cases hi : i < nP
      · simp [hi, ht i hi]
      · simp [hi, hf i hi]
    have hspz_ge : ∀ i, ¬ (i < nP) → (sp d z).testBit i = false := fun i hi => sp_bit_ge hzB d i hi
    have hbase_ge : ∀ i, ¬ (i < nP) → base.testBit i = false := fun i hi => hbase ▸ cutN_ge d rest hrB i hi
    have hspa_ge : ∀ i, ¬ (i < nP) → (sp d a).testBit i = false := fun i hi => sp_bit_ge haB d i hi
    have hspb_ge : ∀ i, ¬ (i < nP) → (sp d b).testBit i = false := fun i hi => sp_bit_ge hbB d i hi
    cases ka <;> cases kb
    · have hfull : Nat.beq (Nat.lor (sp d z) base) fullM = true := mkEq _ (fun i hi => by
        change (sp d z ||| base).testBit i = true; rw [Nat.testBit_or, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · cases h
        · cases h) (fun i hi => by
        change (sp d z ||| base).testBit i = false; rw [Nat.testBit_or, hspz_ge i hi, hbase_ge i hi]; rfl)
      refine ⟨(e, z :: rest), ⟨rest, by simp, hrnd, fun v => by simp [hmemR], by simp; omega⟩, ?_⟩
      set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
      have hm1 : (e, z :: rest) ∈ t1 := by dsimp only [t1]; rw [hfull]; exact List.mem_cons_self
      cases Nat.beq e 0; swap; · exact hm1
      dsimp only
      set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
      have hm2 : (e, z :: rest) ∈ t2 := by
        dsimp only [t2]
        cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM; exact hm1; exact List.mem_cons_of_mem _ hm1
      set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
      have hm3 : (e, z :: rest) ∈ t3 := by
        dsimp only [t3]
        cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact hm2; exact List.mem_cons_of_mem _ hm2
      cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
      cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM = true := mkEq _ (fun i hi => by
        change ((sp d z ||| base) ||| sp d b).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · cases h
        · exact Or.inr h) (fun i hi => by
        change ((sp d z ||| base) ||| sp d b).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspb_ge i hi]; rfl)
      rw [he0]; dsimp only
      refine ⟨(Nat.pred e, z :: b :: rest), ⟨b :: rest, by simp, List.nodup_cons.mpr ⟨hbR, hrnd⟩, fun v => ?_, by simp; omega⟩, ?_⟩
      · simp only [List.mem_cons, hmemR]; tauto
      · set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
        set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
        set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
        have hm3 : (Nat.pred e, z :: b :: rest) ∈ t3 := by dsimp only [t3]; rw [hfull]; exact List.mem_cons_self
        cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
        cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM = true := mkEq _ (fun i hi => by
        change ((sp d z ||| base) ||| sp d a).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨_, h⟩ | ⟨h, _⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · cases h) (fun i hi => by
        change ((sp d z ||| base) ||| sp d a).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi]; rfl)
      rw [he0]; dsimp only
      refine ⟨(Nat.pred e, z :: a :: rest), ⟨a :: rest, by simp, List.nodup_cons.mpr ⟨haR, hrnd⟩, fun v => ?_, by simp; omega⟩, ?_⟩
      · simp only [List.mem_cons, hmemR]; tauto
      · set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
        set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
        have hm2 : (Nat.pred e, z :: a :: rest) ∈ t2 := by dsimp only [t2]; rw [hfull]; exact List.mem_cons_self
        set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
        have hm3 : (Nat.pred e, z :: a :: rest) ∈ t3 := by
          dsimp only [t3]
          cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact hm2; exact List.mem_cons_of_mem _ hm2
        cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
        cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have he1 : Nat.beq (Nat.pred e) 0 = false := by
        cases hb : Nat.beq (Nat.pred e) 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp [Nat.pred_eq_sub_one] at this slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM = true := mkEq _ (fun i hi => by
        change (((sp d z ||| base) ||| sp d a) ||| sp d b).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h) (fun i hi => by
        change (((sp d z ||| base) ||| sp d a) ||| sp d b).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi, hspb_ge i hi]; rfl)
      rw [he0]; dsimp only; rw [he1, hfull]
      refine ⟨(Nat.pred (Nat.pred e), z :: a :: b :: rest), ⟨a :: b :: rest, by simp, habr, fun v => ?_, by simp; omega⟩, List.mem_cons_self⟩
      simp only [List.mem_cons, hmemR]; tauto
  unfold emitPair
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hitCand _
  · obtain ⟨c, hgood, hmem⟩ := hitCand tail
    exact ⟨c, hgood, candPair_mono _ _ _ _ _ _ _ _ _ _ hmem⟩
theorem innerK_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) :
    ∀ (post : List ℕ) (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ},
      c ∈ tail → c ∈ innerK d e thr ws a post acc pre tail
  | [], _, _, _, _, hc => hc
  | b :: post, acc, pre, tail, _, hc =>
    emitPair_mono d e thr ws a b _ _ _ (innerK_mono d e thr ws a post _ _ tail hc)
theorem cutN_revK (d : Bool) (pre post : List ℕ) :
    Nat.lor (cutN d pre) (cutN d post) = cutN d (revK pre post) := by
  rw [revK_eq]; apply Nat.eq_of_testBit_eq; intro i
  change (cutN d pre ||| cutN d post).testBit i = (cutN d (pre.reverse ++ post)).testBit i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or, Bool.or_eq_true, cutN_bit, cutN_bit, cutN_bit]
  simp only [List.mem_append, List.mem_reverse]; constructor
  · rintro (⟨w, hw, hb⟩ | ⟨w, hw, hb⟩)
    · exact ⟨w, Or.inl hw, hb⟩
    · exact ⟨w, Or.inr hw, hb⟩
  · rintro ⟨w, hw | hw, hb⟩
    · exact Or.inl ⟨w, hw, hb⟩
    · exact Or.inr ⟨w, hw, hb⟩
theorem innerK_hit (d : Bool) (e thr x y z : ℕ) (ws : List ℕ) (post : List ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hy : y ∈ post) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (x :: (pre ++ post)).Perm ws → accOK d acc pre → kx.toNat + ky.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ innerK d e thr ws x post acc pre tail := by
  induction post with
  | nil => simp at hy
  | cons b rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidBin e z x y ws kx ky c ∧
      c ∈ emitPair d e thr ws x b (Nat.lor acc (cutN d rest)) (revK pre rest)
        (innerK d e thr ws x rest (Nat.lor acc (sp d b)) (b :: pre) tail)
    rcases List.mem_cons.mp hy with rfl | hy'
    · have hp : (x :: y :: revK pre rest).Perm ws := by
        rw [revK_eq]
        have p1 : (pre.reverse ++ rest).Perm (pre ++ rest) := (List.reverse_perm pre).append_right rest
        have p2 : (y :: (pre ++ rest)).Perm (pre ++ y :: rest) := List.perm_middle.symm
        exact ((p1.cons y).trans p2).cons x |>.trans hperm
      have hbase : Nat.lor acc (cutN d rest) = cutN d (revK pre rest) := by rw [hacc]; exact cutN_revK d pre rest
      have habr := hp.nodup_iff.mpr hnd
      have hxR : x ∉ revK pre rest := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
      have hyR : y ∉ revK pre rest := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hmemR : ∀ v, v ∈ revK pre rest ↔ v ∈ ws ∧ v ≠ x ∧ v ≠ y := by
        intro v; constructor
        · intro hv; exact ⟨hp.subset (by simp [hv]), fun e => hxR (e ▸ hv), fun e => hyR (e ▸ hv)⟩
        · rintro ⟨hv, h1, h2⟩; have := hp.mem_iff.mpr hv; simp [h1, h2] at this; exact this
      let kList : List ℕ :=
        (if kx = true then [x] else []) ++ (if ky = true then [y] else []) ++ revK pre rest
      have hkMem : ∀ v, v ∈ kList ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true) := by
        intro v; simp only [kList, List.mem_append, hmemR]
        cases kx <;> cases ky <;> simp <;> tauto
      refine emitPair_hit d e thr ws x y z (revK pre rest) kx ky _ hwB hzB hz hthr hprop hfresh hnd hp hbase slack ?_
      intro i hi
      obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl hb
      · rw [hkMem] at hw
        rcases hw with ⟨hws, hnx, hny⟩ | ⟨rfl, hkx⟩ | ⟨rfl, hky⟩
        · exact Or.inr (Or.inl ((cutN_bit d _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx, hny⟩, hb⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hkx, hb⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hky, hb⟩))
    · have hp : (x :: ((b :: pre) ++ rest)).Perm ws :=
        (List.perm_middle.symm.cons x).trans hperm
      obtain ⟨c, hgood, hmem⟩ := ih hy' (Nat.lor acc (sp d b)) (b :: pre) tail hp (accOK_cons hacc b) slack cut
      exact ⟨c, hgood, emitPair_mono d e thr ws x b _ _ _ hmem⟩
theorem outerK_hit (d : Bool) (e thr x y z : ℕ) (ws : List ℕ) (post : List ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hx : x ∈ post) (hy : y ∈ post) (hne : x ≠ y) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (pre ++ post).Perm ws → accOK d acc pre → kx.toNat + ky.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ outerK d e thr ws post acc pre tail := by
  have cut_swap :
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) := by
    intro h kept hk; exact h kept (fun v => by rw [hk]; tauto)
  induction post with
  | nil => simp at hx
  | cons a rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ innerK d e thr ws a rest acc pre
      (outerK d e thr ws rest (Nat.lor acc (sp d a)) (a :: pre) tail)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hy' : y ∈ rest := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      have hp : (x :: (pre ++ rest)).Perm ws := List.perm_middle.symm.trans hperm
      exact innerK_hit d e thr x y z ws rest kx ky hwB hzB hz hthr hprop hfresh hnd hy' acc pre _ hp hacc slack cut
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hp : (y :: (pre ++ rest)).Perm ws := List.perm_middle.symm.trans hperm
        obtain ⟨c, hgood, hmem⟩ := innerK_hit d e thr y x z ws rest ky kx hwB hzB (opsN_comm x y z hz)
          hthr hprop hfresh hnd hx' acc pre _ hp hacc (by omega) (cut_swap cut)
        exact ⟨c, goodKidBin_swap hgood, hmem⟩
      · have hp : ((a :: pre) ++ rest).Perm ws := List.perm_middle.symm.trans hperm
        obtain ⟨c, hgood, hmem⟩ := ih hx' hy' (Nat.lor acc (sp d a)) (a :: pre) tail hp (accOK_cons hacc a) slack cut
        exact ⟨c, hgood, innerK_mono d e thr ws a _ _ _ _ hmem⟩
theorem kidsBin_hit (d : Bool) (e h : ℕ) (tl : List ℕ) (x y z : ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ h :: tl, Bounded u) (hzB : Bounded z)
    (hnd : (h :: tl).Nodup) (hx : x ∈ h :: tl) (hy : y ∈ h :: tl) (hne : x ≠ y)
    (hz : z ∈ opsN x y) (hprop : z ≠ 0 ∧ z ≠ allM) (hord : x = h ∨ y = h ∨ h ≤ z) (hfresh : z ∉ h :: tl)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) :
    ∃ c, goodKidBin e z x y (h :: tl) kx ky c ∧ c ∈ kidsBin d e (h :: tl) := by
  have cut_swap :
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) := by
    intro hc kept hk; exact hc kept (fun v => by rw [hk]; tauto)
  unfold kidsBin
  by_cases exh : x = h
  · subst exh
    have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
    exact innerK_hit d e 0 x y z (x :: tl) tl kx ky hwB hzB hz (Nat.zero_le _) hprop hfresh hnd hy' 0 [] _
      (by simp) (accOK_nil d) slack cut
  · by_cases eyh : y = h
    · subst eyh
      have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left hne
      obtain ⟨c, hgood, hmem⟩ := innerK_hit d e 0 y x z (y :: tl) tl ky kx hwB hzB (opsN_comm x y z hz)
        (Nat.zero_le _) hprop hfresh hnd hx' 0 [] _ (by simp) (accOK_nil d) (by omega) (cut_swap cut)
      exact ⟨c, goodKidBin_swap hgood, hmem⟩
    · have hle : h ≤ z := by rcases hord with r | r | r; exact absurd r exh; exact absurd r eyh; exact r
      have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left exh
      have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left eyh
      have hacc : accOK d (sp d h) [h] := by unfold accOK; change sp d h = sp d h ||| 0; simp
      obtain ⟨c, hgood, hmem⟩ := outerK_hit d e h x y z (h :: tl) tl kx ky hwB hzB hz hle hprop hfresh hnd hx' hy' hne
        (sp d h) [h] [] (by simp) hacc slack cut
      exact ⟨c, hgood, innerK_mono d e 0 (h :: tl) h _ _ _ _ hmem⟩
theorem kidsBinRoot_hit (d : Bool) (e : ℕ) (ws : List ℕ) (x y z : ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hnd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hne : x ≠ y)
    (hz : z ∈ opsN x y) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) :
    ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ kidsBinRoot d e ws :=
  outerK_hit d e 0 x y z ws ws kx ky hwB hzB hz (Nat.zero_le _) hprop hfresh hnd hx hy hne
    0 [] [] (by simp) (accOK_nil d) slack cut
theorem emitUn_mono (d' : Bool) (e thr : ℕ) (ws : List ℕ) (a base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (hc : c ∈ tail) :
    c ∈ emitUn d' e thr ws a base rest tail := by
  unfold emitUn; rw [forceN_eq]
  cases Nat.ble thr (negN a); · exact hc
  cases Nat.beq (negN a) 0; swap; · exact hc
  cases isProper (negN a); · exact hc
  cases memN (negN a) ws; swap; · exact hc
  dsimp only
  have m1 : c ∈ (Bool.rec tail ((e, negN a :: rest) :: tail) (Nat.beq (Nat.lor (sp d' (negN a)) base) fullM) : List (ℕ × List ℕ)) := by
    cases Nat.beq (Nat.lor (sp d' (negN a)) base) fullM; exact hc; exact List.mem_cons_of_mem _ hc
  cases Nat.beq e 0; swap; · exact m1
  dsimp only
  cases Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM; exact m1; exact List.mem_cons_of_mem _ m1
theorem emitUn_hit (d' : Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) (rest : List ℕ)
    (ka : Bool) (tail : List (ℕ × List ℕ))
    (hwB : ∀ u ∈ ws, Bounded u)
    (hthr : thr ≤ negN a) (hprop : negN a ≠ 0 ∧ negN a ≠ allM) (hfresh : negN a ∉ ws)
    (hnd : ws.Nodup) (hperm : (a :: rest).Perm ws)
    (hbase : base = cutN d' rest) (slack : ka.toNat ≤ e)
    (cut : ∀ i < nP, (sp d' (negN a)).testBit i = true ∨ (cutN d' rest).testBit i = true ∨
      (ka = true ∧ (sp d' a).testBit i = true)) :
    ∃ c, goodKidUn e (negN a) a ws ka c ∧ c ∈ emitUn d' e thr ws a base rest tail := by
  have har : (a :: rest).Nodup := hperm.nodup_iff.mpr hnd
  have haR : a ∉ rest := (List.nodup_cons.mp har).1
  have hrnd : rest.Nodup := (List.nodup_cons.mp har).2
  have hlen : rest.length + 1 = ws.length := by simpa using hperm.length_eq
  have hmemR : ∀ v, v ∈ rest ↔ v ∈ ws ∧ v ≠ a := by
    intro v; constructor
    · intro hv; exact ⟨hperm.subset (by simp [hv]), fun e => haR (e ▸ hv)⟩
    · rintro ⟨hv, h1⟩; have := hperm.mem_iff.mpr hv; simp [h1] at this; exact this
  have hrB : ∀ u ∈ rest, Bounded u := fun u hu => hwB u (hperm.subset (by simp [hu]))
  have haB : Bounded a := hwB a (hperm.subset (by simp))
  have hzB : Bounded (negN a) := bounded_negN haB
  have hble : Nat.ble thr (negN a) = true := Nat.ble_eq_true_of_le hthr
  have hz0 : Nat.beq (negN a) 0 = false := by
    cases hb : Nat.beq (negN a) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hprop.1
  have hpr : isProper (negN a) = true := isProper_of hprop.1 hprop.2
  have hmemf : memN (negN a) ws = false := memN_false (negN a) ws hfresh
  have mkEq : ∀ (x : ℕ), (∀ i < nP, x.testBit i = true) → (∀ i, ¬ (i < nP) → x.testBit i = false) →
      Nat.beq x fullM = true := by
    intro x ht hf; rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro i
    change x.testBit i = (2 ^ nP - 1).testBit i; rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < nP
    · simp [hi, ht i hi]
    · simp [hi, hf i hi]
  have hspz_ge : ∀ i, ¬ (i < nP) → (sp d' (negN a)).testBit i = false := fun i hi => sp_bit_ge hzB d' i hi
  have hbase_ge : ∀ i, ¬ (i < nP) → base.testBit i = false := fun i hi => hbase ▸ cutN_ge d' rest hrB i hi
  have hspa_ge : ∀ i, ¬ (i < nP) → (sp d' a).testBit i = false := fun i hi => sp_bit_ge haB d' i hi
  unfold emitUn; rw [forceN_eq, hble, hz0, hpr, hmemf]; dsimp only
  cases ka
  · have hfull : Nat.beq (Nat.lor (sp d' (negN a)) base) fullM = true := mkEq _ (fun i hi => by
      change (sp d' (negN a) ||| base).testBit i = true; rw [Nat.testBit_or, Bool.or_eq_true, hbase]
      rcases cut i hi with h | h | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · cases h) (fun i hi => by
      change (sp d' (negN a) ||| base).testBit i = false; rw [Nat.testBit_or, hspz_ge i hi, hbase_ge i hi]; rfl)
    refine ⟨(e, negN a :: rest), ⟨rest, by simp, hrnd, fun v => by simp [hmemR], by simp; omega⟩, ?_⟩
    have hm1 : (e, negN a :: rest) ∈ (Bool.rec tail ((e, negN a :: rest) :: tail) (Nat.beq (Nat.lor (sp d' (negN a)) base) fullM) : List (ℕ × List ℕ)) := by
      rw [hfull]; exact List.mem_cons_self
    cases Nat.beq e 0; swap; · exact hm1
    dsimp only
    cases Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM; exact hm1; exact List.mem_cons_of_mem _ hm1
  · have he0 : Nat.beq e 0 = false := by
      cases hb : Nat.beq e 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
    have hfull : Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM = true := mkEq _ (fun i hi => by
      change ((sp d' (negN a) ||| base) ||| sp d' a).testBit i = true
      rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
      rcases cut i hi with h | h | ⟨_, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) (fun i hi => by
      change ((sp d' (negN a) ||| base) ||| sp d' a).testBit i = false
      rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi]; rfl)
    rw [he0]; dsimp only; rw [hfull]
    refine ⟨(Nat.pred e, negN a :: a :: rest), ⟨a :: rest, by simp, har, fun v => ?_, by simp; omega⟩, List.mem_cons_self⟩
    simp only [List.mem_cons, hmemR]; tauto
theorem unaryK_hit (d' : Bool) (e thr x : ℕ) (ws : List ℕ) (post : List ℕ) (kx : Bool)
    (hwB : ∀ u ∈ ws, Bounded u)
    (hthr : thr ≤ negN x) (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hfresh : negN x ∉ ws)
    (hnd : ws.Nodup) (hx : x ∈ post) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (pre ++ post).Perm ws → accOK d' acc pre → kx.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) →
      ∃ c, goodKidUn e (negN x) x ws kx c ∧ c ∈ unaryK d' e thr ws post acc pre tail := by
  induction post with
  | nil => simp at hx
  | cons a rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidUn e (negN x) x ws kx c ∧
      c ∈ emitUn d' e thr ws a (Nat.lor acc (cutN d' rest)) (revK pre rest)
        (unaryK d' e thr ws rest (Nat.lor acc (sp d' a)) (a :: pre) tail)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hp : (x :: revK pre rest).Perm ws := by
        rw [revK_eq]
        have p1 : (pre.reverse ++ rest).Perm (pre ++ rest) := (List.reverse_perm pre).append_right rest
        have p2 : (x :: (pre ++ rest)).Perm (pre ++ x :: rest) := List.perm_middle.symm
        exact ((p1.cons x).trans p2).trans hperm
      have hbase : Nat.lor acc (cutN d' rest) = cutN d' (revK pre rest) := by rw [hacc]; exact cutN_revK d' pre rest
      have hxr := hp.nodup_iff.mpr hnd
      have hxR : x ∉ revK pre rest := (List.nodup_cons.mp hxr).1
      have hmemR : ∀ v, v ∈ revK pre rest ↔ v ∈ ws ∧ v ≠ x := by
        intro v; constructor
        · intro hv; exact ⟨hp.subset (by simp [hv]), fun e => hxR (e ▸ hv)⟩
        · rintro ⟨hv, h1⟩; have := hp.mem_iff.mpr hv; simp [h1] at this; exact this
      let kList : List ℕ := (if kx = true then [x] else []) ++ revK pre rest
      have hkMem : ∀ v, v ∈ kList ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true) := by
        intro v; simp only [kList, List.mem_append, hmemR]
        cases kx <;> simp <;> tauto
      refine emitUn_hit d' e thr ws x (revK pre rest) kx _ hwB hthr hprop hfresh hnd hp hbase slack ?_
      intro i hi
      obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl hb
      · rw [hkMem] at hw
        rcases hw with ⟨hws, hnx⟩ | ⟨rfl, hkx⟩
        · exact Or.inr (Or.inl ((cutN_bit d' _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx⟩, hb⟩))
        · exact Or.inr (Or.inr ⟨hkx, hb⟩)
    · have hp : ((a :: pre) ++ rest).Perm ws := List.perm_middle.symm.trans hperm
      obtain ⟨c, hgood, hmem⟩ := ih hx' (Nat.lor acc (sp d' a)) (a :: pre) tail hp (accOK_cons hacc a) slack cut
      exact ⟨c, hgood, emitUn_mono d' e thr ws a _ _ _ hmem⟩
theorem kidsUn_hit (d' : Bool) (e h : ℕ) (tl : List ℕ) (x : ℕ) (kx : Bool)
    (hwB : ∀ u ∈ h :: tl, Bounded u)
    (hnd : (h :: tl).Nodup) (hx : x ∈ h :: tl)
    (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hord : x = h ∨ h ≤ negN x) (hfresh : negN x ∉ h :: tl)
    (slack : kx.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) :
    ∃ c, goodKidUn e (negN x) x (h :: tl) kx c ∧ c ∈ kidsUn d' e (h :: tl) := by
  unfold kidsUn
  by_cases exh : x = h
  · subst exh
    have hmemR : ∀ v, v ∈ tl ↔ v ∈ x :: tl ∧ v ≠ x := by
      have hxT : x ∉ tl := (List.nodup_cons.mp hnd).1
      intro v; constructor
      · intro hv; exact ⟨List.mem_cons_of_mem _ hv, fun e => hxT (e ▸ hv)⟩
      · rintro ⟨hv, h1⟩; exact (List.mem_cons.mp hv).resolve_left h1
    let kList : List ℕ := (if kx = true then [x] else []) ++ tl
    have hkMem : ∀ v, v ∈ kList ↔ (v ∈ x :: tl ∧ v ≠ x) ∨ (v = x ∧ kx = true) := by
      intro v; simp only [kList, List.mem_append, hmemR]
      cases kx <;> simp <;> tauto
    refine emitUn_hit d' e 0 (x :: tl) x tl kx _ hwB (Nat.zero_le _) hprop hfresh hnd (.refl _) rfl slack ?_
    intro i hi
    obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hb
    · rw [hkMem] at hw
      rcases hw with ⟨hws, hnx⟩ | ⟨rfl, hkx⟩
      · exact Or.inr (Or.inl ((cutN_bit d' _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx⟩, hb⟩))
      · exact Or.inr (Or.inr ⟨hkx, hb⟩)
  · have hle : h ≤ negN x := hord.resolve_left exh
    have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left exh
    have hacc : accOK d' (sp d' h) [h] := by unfold accOK; change sp d' h = sp d' h ||| 0; simp
    obtain ⟨c, hgood, hmem⟩ := unaryK_hit d' e h x (h :: tl) tl kx hwB hle hprop hfresh hnd hx'
      (sp d' h) [h] [] (by simp) hacc slack cut
    exact ⟨c, hgood, emitUn_mono d' e 0 (h :: tl) h _ _ _ hmem⟩
theorem kidsUnRoot_hit (d' : Bool) (e : ℕ) (ws : List ℕ) (x : ℕ) (kx : Bool)
    (hwB : ∀ u ∈ ws, Bounded u)
    (hnd : ws.Nodup) (hx : x ∈ ws)
    (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hfresh : negN x ∉ ws)
    (slack : kx.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) :
    ∃ c, goodKidUn e (negN x) x ws kx c ∧ c ∈ kidsUnRoot d' e ws :=
  unaryK_hit d' e 0 x ws ws kx hwB (Nat.zero_le _) hprop hfresh hnd hx
    0 [] [] (by simp) (accOK_nil d') slack cut
inductive Step where
  | un (a z : ℕ) : Step
  | bi (a b z : ℕ) : Step
  deriving DecidableEq
def Step.out : Step → ℕ
  | .un _ z => z
  | .bi _ _ z => z
def Step.uses (g : Step) (v : ℕ) : Prop :=
  match g with
  | .un a _ => v = a
  | .bi a b _ => v = a ∨ v = b
def Step.isNot : Step → ℕ
  | .un _ _ => 1
  | .bi _ _ _ => 0
def Step.ok (av : Finset ℕ) : Step → Prop
  | .un a z => a ∈ av ∧ z = negN a ∧ z ≠ 0 ∧ z ≠ allM
  | .bi a b z => a ∈ av ∧ b ∈ av ∧ a ≠ b ∧ z ∈ opsN a b ∧ z ≠ 0 ∧ z ≠ allM
def notCount : List Step → ℕ
  | [] => 0
  | g :: L => g.isNot + notCount L
def run (t : ℕ) : Finset ℕ → List Step → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.ok av ∧ run t (insert g.out av) L
def used (t : ℕ) : List Step → ℕ → Prop
  | [], v => v = t
  | g :: L, v => g.uses v ∨ used t L v
def tight (t : ℕ) : Finset ℕ → List Step → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.ok av ∧ g.out ∉ av ∧ used t L g.out ∧ tight t (insert g.out av) L
def normal : Finset ℕ → List Step → Prop
  | _, [] => True
  | av, g :: L =>
    (∀ g2 ∈ L.head?, ¬ (g2.ok av ∧ g2.out < g.out)) ∧ normal (insert g.out av) L
theorem run_bounded (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ),
    (∀ u ∈ av, Bounded u) → run t av L → ∀ g ∈ L, Bounded g.out
  | [], _, _, _, _, hm => by simp at hm
  | .un a z :: L, av, hav, ⟨⟨ha, hz, _, _⟩, hr⟩, g, hm => by
    have hzB : Bounded z := hz ▸ bounded_negN (hav a ha)
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hzB
    · exact run_bounded t L (insert z av) (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hzB
        · exact hav u hu') hr g hm'
  | .bi a b z :: L, av, hav, ⟨⟨ha, hb, _, hz, _, _⟩, hr⟩, g, hm => by
    have hzB : Bounded z := by
      simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact bounded_and (hav a ha)
      · exact bounded_or (hav a ha) (hav b hb)
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hzB
    · exact run_bounded t L (insert z av) (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hzB
        · exact hav u hu') hr g hm'
theorem run_used_drop (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ) (w : ℕ),
    ¬ used t L w → run t (insert w av) L → run t av L
  | [], av, w, hu, ht => (Finset.mem_insert.mp ht).resolve_left (fun e => hu e.symm)
  | .un a z :: L, av, w, hu, ⟨⟨ha, hz, h0, h1⟩, hr⟩ => by
    have ha' : a ≠ w := fun e => hu (Or.inl e.symm)
    have hu' : ¬ used t L w := fun h => hu (Or.inr h)
    refine ⟨⟨(Finset.mem_insert.mp ha).resolve_left ha', hz, h0, h1⟩, ?_⟩
    rw [Finset.insert_comm] at hr
    exact run_used_drop t L (insert z av) w hu' hr
  | .bi a b z :: L, av, w, hu, ⟨⟨ha, hb, hab, hz, h0, h1⟩, hr⟩ => by
    have ha' : a ≠ w := fun e => hu (Or.inl (Or.inl e.symm))
    have hb' : b ≠ w := fun e => hu (Or.inl (Or.inr e.symm))
    have hu' : ¬ used t L w := fun h => hu (Or.inr h)
    refine ⟨⟨(Finset.mem_insert.mp ha).resolve_left ha', (Finset.mem_insert.mp hb).resolve_left hb', hab, hz, h0, h1⟩, ?_⟩
    rw [Finset.insert_comm] at hr
    exact run_used_drop t L (insert z av) w hu' hr
theorem run_of_tight (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ), tight t av L → run t av L
  | [], _, h => h
  | _ :: L, _, ⟨hok, _, _, ht⟩ => ⟨hok, run_of_tight t L _ ht⟩
theorem tighten (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ), run t av L →
    ∃ L', L'.length ≤ L.length ∧ notCount L' ≤ notCount L ∧ tight t av L' := by
  intro L
  induction L with
  | nil => intro av h; exact ⟨[], Nat.le_refl _, Nat.le_refl _, h⟩
  | cons g L ih =>
    intro av ⟨hok, hr⟩
    obtain ⟨L', hl, hn, ht⟩ := ih (insert g.out av) hr
    by_cases hmem : g.out ∈ av
    · rw [Finset.insert_eq_of_mem hmem] at ht
      exact ⟨L', by simp; omega, by simp [notCount]; omega, ht⟩
    · by_cases hu : used t L' g.out
      · exact ⟨g :: L', by simp; omega, by simp [notCount]; omega, hok, hmem, hu, ht⟩
      · have hr' := run_used_drop t L' av g.out hu (run_of_tight t L' _ ht)
        have aux : ∀ n (M : List Step) (av0 : Finset ℕ), M.length ≤ n → run t av0 M →
            ∃ M', M'.length ≤ M.length ∧ notCount M' ≤ notCount M ∧ tight t av0 M' := by
          intro n; induction n with
          | zero =>
            intro M av0 hM hr0
            cases M with
            | nil => exact ⟨[], Nat.le_refl _, Nat.le_refl _, hr0⟩
            | cons _ _ => simp at hM
          | succ n ihn =>
            intro M av0 hM hr0
            cases M with
            | nil => exact ⟨[], Nat.le_refl _, Nat.le_refl _, hr0⟩
            | cons g0 M0 =>
              obtain ⟨hok0, hr1⟩ := hr0
              obtain ⟨M1, hM1, hn1, ht1⟩ := ihn M0 (insert g0.out av0) (by simp at hM; omega) hr1
              by_cases hm0 : g0.out ∈ av0
              · rw [Finset.insert_eq_of_mem hm0] at ht1
                exact ⟨M1, by simp; omega, by simp [notCount]; omega, ht1⟩
              · by_cases hu0 : used t M1 g0.out
                · exact ⟨g0 :: M1, by simp; omega, by simp [notCount]; omega, hok0, hm0, hu0, ht1⟩
                · obtain ⟨M2, hM2, hn2, ht2⟩ := ihn M1 av0 (by simp at hM; omega)
                    (run_used_drop t M1 av0 g0.out hu0 (run_of_tight t M1 _ ht1))
                  exact ⟨M2, by simp; omega, by simp [notCount]; omega, ht2⟩
        obtain ⟨M', hM', hnM', htM'⟩ := aux L'.length L' av (Nat.le_refl _) hr'
        exact ⟨M', by simp; omega, by simp [notCount]; omega, htM'⟩
def invs : List Step → ℕ
  | [] => 0
  | g :: L => (L.filter (fun g2 => decide (g2.out < g.out))).length + invs L
theorem swap_invs (g1 g2 : Step) (L : List Step) (h : g2.out < g1.out) :
    invs (g2 :: g1 :: L) < invs (g1 :: g2 :: L) := by
  have h1 : decide (g2.out < g1.out) = true := decide_eq_true h
  have h2 : decide (g1.out < g2.out) = false := decide_eq_false (Nat.not_lt_of_gt h)
  simp only [invs, List.filter_cons, h1, h2, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
  omega
theorem step_ok_mono {av av' : Finset ℕ} {g : Step} (hsub : av ⊆ av') (h : g.ok av) : g.ok av' := by
  cases g with
  | un a z => exact ⟨hsub h.1, h.2⟩
  | bi a b z => exact ⟨hsub h.1, hsub h.2.1, h.2.2⟩
theorem not_uses_of_ok_fresh {av : Finset ℕ} {g1 g2 : Step} (hfresh : g1.out ∉ av) (hok : g2.ok av) :
    ¬ g2.uses g1.out := by
  cases g2 with
  | un a z => intro h; exact hfresh (h ▸ hok.1)
  | bi a b z => rintro (h | h); exact hfresh (h ▸ hok.1); exact hfresh (h ▸ hok.2.1)
theorem used_iff (t : ℕ) (L : List Step) (v : ℕ) : used t L v ↔ v = t ∨ ∃ g ∈ L, g.uses v := by
  induction L with
  | nil => simp [used]
  | cons g L ih => simp [used, ih]; tauto
theorem used_perm {t : ℕ} {L1 L2 : List Step} (hp : L1.Perm L2) (v : ℕ) : used t L1 v ↔ used t L2 v := by
  simp only [used_iff]
  constructor
  · rintro (h | ⟨g, hg, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hp.mem_iff.mp hg, hu⟩
  · rintro (h | ⟨g, hg, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hp.mem_iff.mpr hg, hu⟩
theorem notCount_perm {L1 L2 : List Step} (hp : L1.Perm L2) : notCount L1 = notCount L2 := by
  induction hp with
  | nil => rfl
  | cons g _ ih => simp [notCount, ih]
  | swap g1 g2 _ => simp [notCount]; omega
  | trans _ _ h1 h2 => exact h1.trans h2
theorem sort_normal_tight (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ),
    tight t av L → ∃ L', L'.length = L.length ∧ notCount L' = notCount L ∧ tight t av L' ∧ normal av L' := by
  have aux : ∀ (m : ℕ) (L : List Step) (av : Finset ℕ),
      invs L ≤ m → tight t av L →
      ∃ L', L'.Perm L ∧ tight t av L' ∧ normal av L' := by
    intro m; induction m with
    | zero =>
      intro L av hm ht
      refine ⟨L, List.Perm.refl _, ht, ?_⟩
      clear ht
      induction L generalizing av with
      | nil => trivial
      | cons g1 L ih =>
        simp only [invs, Nat.le_zero, Nat.add_eq_zero_iff] at hm
        refine ⟨?_, ih (insert g1.out av) (by omega)⟩
        cases L with
        | nil => simp
        | cons g2 L' =>
          intro g hg hbad
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
          subst hg
          have hc := hm.1
          simp only [List.filter_cons, decide_eq_true hbad.2, ite_true, List.length_cons] at hc
          omega
    | succ m ih =>
      have step : ∀ (L : List Step) (av : Finset ℕ), tight t av L →
          (∃ L', L'.Perm L ∧ tight t av L' ∧ invs L' < invs L) ∨ normal av L := by
        intro L
        induction L with
        | nil => intro _ _; exact Or.inr trivial
        | cons g1 L ihL =>
          intro av ht
          cases L with
          | nil => exact Or.inr ⟨by simp, trivial⟩
          | cons g2 L' =>
            by_cases hbad : g2.ok av ∧ g2.out < g1.out
            · left
              obtain ⟨hok1, hf1, hu1, hok2, hf2, hu2, ht'⟩ := ht
              have hnu : ¬ g2.uses g1.out := not_uses_of_ok_fresh hf1 hbad.1
              have hu1' : used t L' g1.out := hu1.resolve_left hnu
              have hne : g2.out ≠ g1.out := fun e => hf2 (e ▸ Finset.mem_insert_self _ _)
              have hf2' : g2.out ∉ av := fun hm => hf2 (Finset.mem_insert_of_mem hm)
              have hf1' : g1.out ∉ insert g2.out av := by
                intro hm; rcases Finset.mem_insert.mp hm with e | hm
                · exact hne e.symm
                · exact hf1 hm
              refine ⟨g2 :: g1 :: L', List.Perm.swap g1 g2 L', ?_, swap_invs g1 g2 L' hbad.2⟩
              refine ⟨hbad.1, hf2', Or.inr hu2, step_ok_mono (Finset.subset_insert _ _) hok1, hf1', hu1', ?_⟩
              simpa [Finset.insert_comm] using ht'
            · rcases ihL (insert g1.out av) ht.2.2.2 with ⟨L2, hp2, ht2, hi2⟩ | hno
              · left
                have hfl : (L2.filter (fun g => decide (g.out < g1.out))).length =
                    ((g2 :: L').filter (fun g => decide (g.out < g1.out))).length :=
                  (hp2.filter _).length_eq
                refine ⟨g1 :: L2, hp2.cons g1, ⟨ht.1, ht.2.1, (used_perm hp2 g1.out).mpr ht.2.2.1, ht2⟩, ?_⟩
                show (L2.filter (fun g => decide (g.out < g1.out))).length + invs L2 <
                  ((g2 :: L').filter (fun g => decide (g.out < g1.out))).length + invs (g2 :: L')
                rw [hfl]; omega
              · exact Or.inr ⟨by intro g hg; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg; subst hg; exact hbad, hno⟩
      intro L av hm ht
      rcases step L av ht with ⟨L1, hp1, ht1, hi1⟩ | hno
      · obtain ⟨L2, hp2, ht2, hn2⟩ := ih L1 av (by omega) ht1
        exact ⟨L2, hp2.trans hp1, ht2, hn2⟩
      · exact ⟨L, List.Perm.refl _, ht, hno⟩
  intro L av ht
  obtain ⟨L', hp, ht', hn⟩ := aux (invs L) L av (Nat.le_refl _) ht
  exact ⟨L', hp.length_eq, notCount_perm hp, ht', hn⟩
theorem run_sep_t (i : ℕ) (hi : i < nP) :
    ∀ (L : List Step) (av : Finset ℕ),
      (∀ u ∈ av, Bounded u) → run fullM av L →
      ∃ w ∈ av, used fullM L w ∧ (sp (Nat.ble 1 (notCount L)) w).testBit i = true := by
  intro L
  induction L with
  | nil =>
    intro av _ hr
    have hD : (sp false fullM).testBit i = true := by
      rw [sp_bit bounded_fullM false i hi]
      change (2 ^ nP - 1).testBit i && !(2 ^ nP - 1).testBit (nP + i) = true
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      have hge : ¬ (nP + i < nP) := by omega
      simp [hi, hge]
    exact ⟨fullM, hr, rfl, hD⟩
  | cons g L ih =>
    intro av hav ⟨hok, hr⟩
    have hzB : Bounded g.out := by
      cases g with
      | un a z => exact hok.2.1 ▸ bounded_negN (hav a hok.1)
      | bi a b z =>
        have hz := hok.2.2.2.1
        simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact bounded_and (hav a hok.1)
        · exact bounded_or (hav a hok.1) (hav b hok.2.1)
    have hav' : ∀ u ∈ insert g.out av, Bounded u := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hzB
      · exact hav u hu'
    obtain ⟨w, hw, hu, hp⟩ := ih (insert g.out av) hav' hr
    cases g with
    | un a z =>
      have hble : Nat.ble 1 (notCount (.un a z :: L)) = true := by
        simp [notCount, Step.isNot]
      rw [hble]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ⟨a, hok.1, Or.inl rfl, un_sep _ i hi a (hav a hok.1) (hok.2.1 ▸ hp)⟩
      · exact ⟨w, hw', Or.inr hu, sp_weaken _ i hi w (hav w hw') hp⟩
    | bi a b z =>
      have hble : Nat.ble 1 (notCount (.bi a b z :: L)) = Nat.ble 1 (notCount L) := by
        simp [notCount, Step.isNot]
      rw [hble]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rcases ops_sep _ i hi a b w (hav a hok.1) (hav b hok.2.1) hok.2.2.2.1 hp with h | h
        · exact ⟨a, hok.1, Or.inl (Or.inl rfl), h⟩
        · exact ⟨b, hok.2.1, Or.inl (Or.inr rfl), h⟩
      · exact ⟨w, hw', Or.inr hu, hp⟩
theorem single_of {t : ℕ} {ws : List ℕ} (hn : ws.Nodup) (ht : t ∈ ws) (h : ∀ v ∈ ws, v = t) : ws = [t] := by
  have sub : ws.toFinset ⊆ {t} := fun v hv => Finset.mem_singleton.mpr (h v (List.mem_toFinset.mp hv))
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn, Finset.card_singleton] at c
  match ws, ht, h, c with
  | [w], _, h, _ => rw [h w (by simp)]
  | _ :: _ :: _, _, _, c => simp at c
theorem short_of2 {a b : ℕ} {ws : List ℕ} (ka kb : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, (v = a ∧ ka = false) ∨ (v = b ∧ kb = false)) : ws.length + ka.toNat + kb.toNat ≤ 2 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) ∪ (if kb = false then {b} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  have u := Finset.card_union_le (if ka = false then ({a} : Finset ℕ) else ∅) (if kb = false then {b} else ∅)
  cases ka <;> cases kb <;> simp at c u ⊢ <;> omega
theorem short_of1 {a : ℕ} {ws : List ℕ} (ka : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, v = a ∧ ka = false) : ws.length + ka.toNat ≤ 1 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩; simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  cases ka <;> simp at c ⊢ <;> omega
theorem frontier_card (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ) (ws : List ℕ), tight t av L → ws.Nodup →
    (∀ v ∈ ws, v ∈ av ∧ used t L v) → ws.length + notCount L ≤ L.length + 1 := by
  intro L
  induction L with
  | nil =>
    intro av ws _ hn hm
    cases ws with
    | nil => simp [notCount]
    | cons w l =>
      have e := single_of hn ((hm w (by simp)).2 ▸ List.mem_cons_self) (fun v hv => (hm v hv).2)
      rw [e]; simp [notCount]
  | cons g L ih =>
    intro av ws ht hn hm
    classical
    have hz : g.out ∉ ws := fun h => ht.2.1 (hm _ h).1
    have c1 := ih (insert g.out av) (g.out :: ws.filter (fun v => decide (used t L v))) ht.2.2.2
      (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem (hm v this.1).1, of_decide_eq_true this.2⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used t L v))
    cases g with
    | un a z =>
      have c2 := short_of1 (a := a) false (hn.filter (fun v => !decide (used t L v)))
        (by
          intro v hv
          have hv' := List.mem_filter.mp hv
          have nu : ¬ used t L v := by simpa using hv'.2
          exact ⟨(hm v hv'.1).2.resolve_right nu, rfl⟩)
      simp only [List.length_cons, notCount, Step.isNot] at c1 c2 ⊢; omega
    | bi a b z =>
      have c2 := short_of2 (a := a) (b := b) false false (hn.filter (fun v => !decide (used t L v)))
        (by
          intro v hv
          have hv' := List.mem_filter.mp hv
          have nu : ¬ used t L v := by simpa using hv'.2
          rcases (hm v hv'.1).2.resolve_right nu with e | e
          · exact Or.inl ⟨e, rfl⟩
          · exact Or.inr ⟨e, rfl⟩)
      simp only [List.length_cons, notCount, Step.isNot] at c1 c2 ⊢; omega
theorem step_child_bi (av : Finset ℕ) (a b z : ℕ) (L' : List Step) (ws : List ℕ) (e k : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (ht : tight fullM av (.bi a b z :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM (.bi a b z :: L') v)
    (he : e + ws.length + notCount (.bi a b z :: L') = k + 2) :
    ∃ ka kb : Bool, ka.toNat + kb.toNat ≤ e ∧ a ∈ ws ∧ b ∈ ws ∧ z ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
        (∀ i < nP, ∃ w ∈ z :: kept, (sp (Nat.ble 1 (notCount L')) w).testBit i = true) ∧
        (kept.Nodup → (z :: kept).Nodup) ∧
        (∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v) := by
  classical
  have ha : a ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl (Or.inl rfl)⟩
  have hb : b ∈ ws := (hm _).mpr ⟨ht.1.2.1, Or.inl (Or.inr rfl)⟩
  have hz : z ∉ ws := fun h => ht.2.1 ((hm _).mp h).1
  have hzB : Bounded z := by
    have hz' := ht.1.2.2.2.1
    simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with rfl | rfl
    · exact bounded_and (hav a ht.1.1)
    · exact bounded_or (hav a ht.1.1) (hav b ht.1.2.1)
  have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hzB
    · exact hav u hu'
  refine ⟨decide (used fullM L' a), decide (used fullM L' b), ?_, ha, hb, hz, ?_⟩
  · have c1 := frontier_card fullM L' (insert z av) (z :: ws.filter (fun v => decide (used fullM L' v)))
      ht.2.2.2 (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of2 (a := a) (b := b) (decide (used fullM L' a)) (decide (used fullM L' b))
      (hn.filter (fun v => !decide (used fullM L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used fullM L' v := by simpa using hv'.2
        rcases ((hm v).mp hv'.1).2.resolve_right nu with e | e
        · exact Or.inl ⟨e, by rw [← e]; simpa using nu⟩
        · exact Or.inr ⟨e, by rw [← e]; simpa using nu⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used fullM L' v))
    simp only [List.length_cons, notCount, Step.isNot] at c1 he; omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used fullM L' v := by
      intro v; rw [hk v]; constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with (e | e) | e
          · exact absurd e h2
          · exact absurd e h3
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
        · exact ⟨ht.1.2.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = a
        · exact Or.inr (Or.inl ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩)
        · by_cases e2 : v = b
          · exact Or.inr (Or.inr ⟨e2, by rw [← e2]; exact decide_eq_true h2⟩)
          · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr h2⟩, e1, e2⟩
    have mem : ∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v := by
      intro v; rw [List.mem_cons, key v, Finset.mem_insert]; constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ht.2.2.1⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => ht.2.1 ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L' (insert z av) hav' (run_of_tight fullM L' _ ht.2.2.2)
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩
theorem step_child_un (av : Finset ℕ) (a z : ℕ) (L' : List Step) (ws : List ℕ) (e k : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (ht : tight fullM av (.un a z :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM (.un a z :: L') v)
    (he : e + ws.length + notCount (.un a z :: L') = k + 2) :
    ∃ ka : Bool, ka.toNat ≤ e ∧ a ∈ ws ∧ z ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a) ∨ (v = a ∧ ka = true)) →
        (∀ i < nP, ∃ w ∈ z :: kept, (sp (Nat.ble 1 (notCount L')) w).testBit i = true) ∧
        (kept.Nodup → (z :: kept).Nodup) ∧
        (∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v) := by
  classical
  have ha : a ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl rfl⟩
  have hz : z ∉ ws := fun h => ht.2.1 ((hm _).mp h).1
  have hzB : Bounded z := ht.1.2.1 ▸ bounded_negN (hav a ht.1.1)
  have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hzB
    · exact hav u hu'
  refine ⟨decide (used fullM L' a), ?_, ha, hz, ?_⟩
  · have c1 := frontier_card fullM L' (insert z av) (z :: ws.filter (fun v => decide (used fullM L' v)))
      ht.2.2.2 (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of1 (a := a) (decide (used fullM L' a))
      (hn.filter (fun v => !decide (used fullM L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used fullM L' v := by simpa using hv'.2
        have e := ((hm v).mp hv'.1).2.resolve_right nu
        exact ⟨e, by rw [← e]; simpa using nu⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used fullM L' v))
    simp only [List.length_cons, notCount, Step.isNot] at c1 he; omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used fullM L' v := by
      intro v; rw [hk v]; constructor
      · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with e | e
          · exact absurd e h2
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = a
        · exact Or.inr ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩
        · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr h2⟩, e1⟩
    have mem : ∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v := by
      intro v; rw [List.mem_cons, key v, Finset.mem_insert]; constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ht.2.2.1⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => ht.2.1 ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L' (insert z av) hav' (run_of_tight fullM L' _ ht.2.2.2)
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩
theorem isGoal_single : isGoal [fullM] = true := by
  change Nat.beq fullM fullM = true; exact Nat.beq_refl _
theorem anyK_of_mem (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (d : ℕ × List ℕ)
    (hm : d ∈ l) (hf : f d.1 d.2 = true) : anyK f l = true := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    change Bool.rec (anyK f xs) true (f x.1 x.2) = true
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [hf]
    · cases f x.1 x.2
      · exact ih hm'
      · rfl
theorem normal_head_ord {av : Finset ℕ} {g : Step} {L' : List Step}
    (hno : ∀ g2 ∈ L'.head?, ¬ (g2.ok av ∧ g2.out < g.out))
    (ht : tight fullM (insert g.out av) L') :
    ∀ g2 ∈ L'.head?, g2.uses g.out ∨ g.out ≤ g2.out := by
  intro g2 hg2
  have nn := hno g2 hg2
  cases L' with
  | nil => simp at hg2
  | cons g2' L'' =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg2
    subst hg2
    have hok := ht.1
    cases g2' with
    | un a z =>
      by_cases c1 : a = g.out
      · exact Or.inl c1.symm
      · right; apply Nat.le_of_not_lt; intro lt
        exact nn ⟨⟨(Finset.mem_insert.mp hok.1).resolve_left c1, hok.2⟩, lt⟩
    | bi a b z =>
      by_cases c1 : a = g.out
      · exact Or.inl (Or.inl c1.symm)
      · by_cases c2 : b = g.out
        · exact Or.inl (Or.inr c2.symm)
        · right; apply Nat.le_of_not_lt; intro lt
          exact nn ⟨⟨(Finset.mem_insert.mp hok.1).resolve_left c1,
            (Finset.mem_insert.mp hok.2.1).resolve_left c2, hok.2.2⟩, lt⟩
theorem anyK_append_false (f : ℕ → List ℕ → Bool) : ∀ l1 l2 : List (ℕ × List ℕ), anyK f l1 = false →
    anyK f l2 = false → anyK f (l1 ++ l2) = false := by
  intro l1
  induction l1 with
  | nil => intro _ _ h2; exact h2
  | cons d l1 ih =>
    intro l2 h1 h2
    change Bool.rec (anyK f l1) true (f d.1 d.2) = false at h1
    change Bool.rec (anyK f (l1 ++ l2)) true (f d.1 d.2) = false
    cases hd : f d.1 d.2
    · rw [hd] at h1; exact ih l2 h1 h2
    · rw [hd] at h1; exact absurd h1 (by simp)
theorem chainK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (s n s2 : ℕ) (he : s + n = s2)
    (h1 : anyK f ((l.drop s).take n) = false) (h2 : anyK f (l.drop s2) = false) :
    anyK f (l.drop s) = false := by
  have hd : (l.drop s).drop n = l.drop s2 := by rw [List.drop_drop, he]
  rw [← List.take_append_drop n (l.drop s), hd]
  exact anyK_append_false f _ _ h1 h2
def evalGate (w : List ℕ) (g : Gate) : ℕ :=
  match g.op, g.inputs with
  | .and, [] => allM
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => Nat.land (w.getD i 0) (w.getD j 0)
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => Nat.lor (w.getD i 0) (w.getD j 0)
  | .not, [] => allM
  | .not, i :: _ => negN (w.getD i 0)
  | _, _ => 0
def evalGates (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun acc g => acc ++ [evalGate acc g]) w
theorem getD_mem_prop {P : ℕ → Prop} {w : List ℕ} (hw : ∀ u ∈ w, P u) (h0 : P 0) (i : ℕ) :
    P (w.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact h0
  | some u => exact hw u (List.mem_of_getElem? h)
theorem evalGate_bounded {w : List ℕ} (hb : ∀ u ∈ w, Bounded u) (g : Gate) :
    Bounded (evalGate w g) := by
  obtain ⟨op, ins⟩ := g
  cases op <;> cases ins with
  | nil => first | exact bounded_zero | exact bounded_allM
  | cons i ins =>
    cases ins with
    | nil =>
      first
      | exact bounded_zero
      | exact getD_mem_prop hb bounded_zero i
      | exact bounded_negN (getD_mem_prop hb bounded_zero i)
    | cons j ins =>
      first
      | exact bounded_zero
      | exact bounded_and (getD_mem_prop hb bounded_zero i)
      | exact bounded_or (getD_mem_prop hb bounded_zero i) (getD_mem_prop hb bounded_zero j)
      | exact bounded_negN (getD_mem_prop hb bounded_zero i)
def holds (av : Finset ℕ) (u : ℕ) : Prop := u = 0 ∨ u = allM ∨ u ∈ av
theorem compile_all (hnP : 0 < nP) (allowNot : Bool) (gs : List Gate) (out : ℕ) :
    ∀ (w : List ℕ) (av : Finset ℕ),
      (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ (allowNot = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2) →
      (∀ u ∈ w, Bounded u) → (∀ u ∈ w, holds av u) →
      (evalGates gs w).getD out 0 = fullM →
      ∃ L : List Step, L.length ≤ gs.length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
  induction gs with
  | nil =>
    intro w av _ _ hw hout
    have hf : holds av fullM := hout ▸ getD_mem_prop hw (.inl rfl) out
    have hne0 : fullM ≠ 0 := by
      intro h; have := congrArg (fun n => n.testBit 0) h
      change (2 ^ nP - 1).testBit 0 = false at this
      rw [Nat.testBit_two_pow_sub_one] at this; simp [hnP] at this
    have hneA : fullM ≠ allM := by
      intro h; have := congrArg (fun n => n.testBit nP) h
      change (2 ^ nP - 1).testBit nP = (2 ^ (nP + nP) - 1).testBit nP at this
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one] at this
      have h2 : nP < nP + nP := by omega
      simp [h2] at this
    rcases hf with h | h | h
    · exact absurd h hne0
    · exact absurd h hneA
    · exact ⟨[], Nat.le_refl _, fun _ => rfl, h⟩
  | cons g gs ih =>
    intro w av hg hb hw hout
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have hbw : ∀ u ∈ w ++ [evalGate w g], Bounded u := by
      intro u hu; rcases List.mem_append.mp hu with hu | hu
      · exact hb u hu
      · rw [List.mem_singleton.mp hu]; exact evalGate_bounded hb g
    have stay : holds av (evalGate w g) →
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      intro hz
      obtain ⟨L, hl, hn, hr⟩ := ih (w ++ [evalGate w g]) av hgs hbw (fun u hu => by
        rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hz) hout
      exact ⟨L, by simp; omega, hn, hr⟩
    have stepBi (a b z : ℕ) (ha : a ∈ av) (hb' : b ∈ av) (hab : a ≠ b) (hz : z ∈ opsN a b)
        (heq : evalGate w g = z) :
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      by_cases hz0 : z = 0
      · exact stay (.inl (heq.trans hz0))
      · by_cases hz1 : z = allM
        · exact stay (.inr (.inl (heq.trans hz1)))
        · obtain ⟨L, hl, hn, hr⟩ := ih (w ++ [evalGate w g]) (insert z av) hgs hbw (fun u hu => by
            rcases List.mem_append.mp hu with hu | hu
            · rcases hw u hu with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (Finset.mem_insert_of_mem h))
            · rw [List.mem_singleton.mp hu, heq]; exact .inr (.inr (Finset.mem_insert_self _ _))) hout
          exact ⟨.bi a b z :: L, by simp; omega, fun hno => by simp [notCount, Step.isNot, hn hno],
            ⟨ha, hb', hab, hz, hz0, hz1⟩, hr⟩
    have stepUn (hallow : allowNot = true) (a : ℕ) (ha : a ∈ av) (heq : evalGate w g = negN a) :
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      by_cases hz0 : negN a = 0
      · exact stay (.inl (heq.trans hz0))
      · by_cases hz1 : negN a = allM
        · exact stay (.inr (.inl (heq.trans hz1)))
        · obtain ⟨L, hl, _, hr⟩ := ih (w ++ [evalGate w g]) (insert (negN a) av) hgs hbw (fun u hu => by
            rcases List.mem_append.mp hu with hu | hu
            · rcases hw u hu with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (Finset.mem_insert_of_mem h))
            · rw [List.mem_singleton.mp hu, heq]; exact .inr (.inr (Finset.mem_insert_self _ _))) hout
          exact ⟨.un a (negN a) :: L, by simp; omega, (fun hno => by rw [hallow] at hno; cases hno),
            ⟨ha, rfl, hz0, hz1⟩, hr⟩
    obtain ⟨op, ins⟩ := g
    obtain ⟨hop, hlen⟩ := hg ⟨op, ins⟩ List.mem_cons_self
    have rdh := getD_mem_prop hw (.inl rfl)
    have rdb := getD_mem_prop hb bounded_zero
    rcases hop with rfl | rfl | ⟨hallow, rfl⟩
    · match ins, hlen with
      | [], _ => exact stay (.inr (.inl rfl))
      | [i], _ => exact stay (rdh i)
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; left; dsimp only [evalGate]; rw [ha0]; exact Nat.zero_and _
        · apply stay
          rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [ha1]; exact allM_and_of (rdb j)]
          exact rdh j
        · rcases rdh j with hb0 | hb1 | hbM
          · apply stay; left; dsimp only [evalGate]; rw [hb0]; exact Nat.and_zero _
          · apply stay
            rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD i 0 by dsimp only [evalGate]; rw [hb1]; exact and_allM_of (rdb i)]
            exact .inr (.inr haM)
          · by_cases hab : w.getD i 0 = w.getD j 0
            · apply stay
              rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [hab]; exact Nat.and_self _]
              exact .inr (.inr hbM)
            · exact stepBi (w.getD i 0) (w.getD j 0) (Nat.land (w.getD i 0) (w.getD j 0)) haM hbM hab (by simp [opsN]) rfl
    · match ins, hlen with
      | [], _ => exact stay (.inl rfl)
      | [i], _ => exact stay (rdh i)
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay
          rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [ha0]; exact Nat.zero_or _]
          exact rdh j
        · apply stay; right; left; dsimp only [evalGate]; rw [ha1]; exact allM_or_of (rdb j)
        · rcases rdh j with hb0 | hb1 | hbM
          · apply stay
            rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD i 0 by dsimp only [evalGate]; rw [hb0]; exact Nat.or_zero _]
            exact .inr (.inr haM)
          · apply stay; right; left; dsimp only [evalGate]; rw [hb1]; exact or_allM_of (rdb i)
          · by_cases hab : w.getD i 0 = w.getD j 0
            · apply stay
              rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [hab]; exact Nat.or_self _]
              exact .inr (.inr hbM)
            · exact stepBi (w.getD i 0) (w.getD j 0) (Nat.lor (w.getD i 0) (w.getD j 0)) haM hbM hab (by simp [opsN]) rfl
    · match ins, hlen with
      | [], _ => exact stay (.inr (.inl rfl))
      | [i], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; right; left; dsimp only [evalGate]; rw [ha0]; exact negN_zero
        · apply stay; left; dsimp only [evalGate]; rw [ha1]; exact negN_allM
        · exact stepUn hallow (w.getD i 0) haM rfl
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; right; left; dsimp only [evalGate]; rw [ha0]; exact negN_zero
        · apply stay; left; dsimp only [evalGate]; rw [ha1]; exact negN_allM
        · exact stepUn hallow (w.getD i 0) haM rfl
end BaseCircuit
namespace ColourReflection
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def mask256 : Nat := 2 ^ 256 - 1
def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b
def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs
def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws
section RunInd
variable {d y : Nat}
theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)
theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end RunInd
theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)
theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]
def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)
def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)
theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]
theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]
theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all
theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all
theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]
theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩
theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩
theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]
theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp
theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)
theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0
def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w
theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]
theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]
def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0
theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i
theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]
theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]
namespace Bridge7
end Bridge7
namespace Bridge6
end Bridge6
end ColourReflection
namespace Dec01Guarded
open BaseCircuit PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def directed (s : Bool) (w i : ℕ) : Prop :=
  w.testBit i = !s ∧ w.testBit (nP + i) = s
def orientedCover (ws : List ℕ) : Prop :=
  ∃ sign : ℕ → Bool, ∀ i < nP, ∃ w ∈ ws, directed (sign w) w i
theorem binary_directed {s : Bool} {a b z i : ℕ} (hop : z ∈ opsN a b)
    (h : directed s z i) : directed s a i ∨ directed s b i := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl
  · change (a &&& b).testBit i = !s ∧ (a &&& b).testBit (nP+i) = s at h
    simp only [Nat.testBit_and] at h
    unfold directed
    cases s <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP+i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP+i) <;> simp_all
  · change (a ||| b).testBit i = !s ∧ (a ||| b).testBit (nP+i) = s at h
    simp only [Nat.testBit_or] at h
    unfold directed
    cases s <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP+i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP+i) <;> simp_all
theorem unary_directed {s : Bool} {a i : ℕ} (hi : i < nP)
    (h : directed s (negN a) i) : directed (!s) a i := by
  have h1 : i < nP + nP := by omega
  have h2 : nP + i < nP + nP := by omega
  cases s <;> cases h3 : a.testBit i <;> cases h4 : a.testBit (nP+i) <;>
    simp_all [directed, negN, allM, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
theorem oriented_of_tight (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : ws.length + notCount L = k + 1) : orientedCover ws := by
  induction L generalizing av ws k with
  | nil =>
    refine ⟨fun _ => false, fun i hi => ⟨fullM, (hm _).mpr ⟨ht, rfl⟩, ?_⟩⟩
    have h2 : ¬ nP + i < nP := by omega
    simp [directed, fullM, Nat.testBit_two_pow_sub_one, hi, h2]
  | cons g L ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have hl' : L.length ≤ k := by simpa using hl
      have bound : Bounded g.out :=
        run_bounded fullM (g :: L) av hav (run_of_tight fullM _ _ ht) g (by simp)
      have hav' : ∀ u ∈ insert g.out av, Bounded u := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact bound
        · exact hav _ h
      cases g with
      | bi a b z =>
        obtain ⟨ka,kb,slack,ha,hb,_,next⟩ := step_child_bi av a b z L ws 0 k hav ht hl' hn hm (by omega)
        have hf : ka = false ∧ kb = false := by cases ka <;> cases kb <;> simp at slack ⊢
        rcases hf with ⟨rfl,rfl⟩
        let rest := (ws.erase a).erase b
        have hd := hn.erase a
        have hrest : ∀ w, w ∈ rest ↔ w ∈ ws ∧ w ≠ a ∧ w ≠ b := by
          intro w
          rw [show rest = (ws.erase a).erase b from rfl, hd.mem_erase_iff, hn.mem_erase_iff]
          tauto
        obtain ⟨_,hd',hm'⟩ := next rest (by simpa using hrest)
        have hb' : b ∈ ws.erase a := hn.mem_erase_iff.mpr ⟨Ne.symm ht.1.2.2.1, hb⟩
        have hlen : (z :: rest).length + notCount L = k + 1 := by
          have hp := List.length_pos_of_mem hb'
          have hq := List.length_pos_of_mem ha
          simp only [rest, List.length_cons, List.length_erase_of_mem hb', List.length_erase_of_mem ha] at hp ⊢
          simp only [notCount, Step.isNot] at he
          omega
        obtain ⟨s,hs⟩ := ih _ _ _ hav' ht.2.2.2 hl' (hd' (hd.erase b)) hm' hlen
        refine ⟨fun w => if w = a ∨ w = b then s z else s w, ?_⟩
        intro i hi
        obtain ⟨w,hw,h⟩ := hs i hi
        rcases List.mem_cons.mp hw with rfl | hwr
        · rcases binary_directed ht.1.2.2.2.1 h with h | h
          · exact ⟨a,ha,by simpa using h⟩
          · exact ⟨b,hb,by simpa using h⟩
        · obtain ⟨hw,ha,hb⟩ := (hrest w).mp hwr
          exact ⟨w,hw,by simpa [ha,hb] using h⟩
      | un a z =>
        obtain ⟨ka,slack,ha,_,next⟩ := step_child_un av a z L ws 0 k hav ht hl' hn hm (by omega)
        have hf : ka = false := by cases ka <;> simp at slack ⊢
        subst ka
        have hrest : ∀ w, w ∈ ws.erase a ↔ w ∈ ws ∧ w ≠ a := by
          intro w
          rw [hn.mem_erase_iff, and_comm]
        obtain ⟨_,hd',hm'⟩ := next (ws.erase a) (by simpa using hrest)
        have hlen : (z :: ws.erase a).length + notCount L = k + 1 := by
          have hp := List.length_pos_of_mem ha
          simp only [List.length_cons, List.length_erase_of_mem ha]
          simp only [notCount, Step.isNot] at he
          omega
        obtain ⟨s,hs⟩ := ih _ _ _ hav' ht.2.2.2 hl' (hd' (hn.erase a)) hm' hlen
        refine ⟨fun w => if w = a then !(s z) else s w, ?_⟩
        intro i hi
        obtain ⟨w,hw,h⟩ := hs i hi
        rcases List.mem_cons.mp hw with rfl | hwr
        · have hz : w = negN a := ht.1.2.1
          exact ⟨a,ha,by simpa using unary_directed hi (hz ▸ h : directed (s w) (negN a) i)⟩
        · obtain ⟨hw,ha⟩ := (hrest w).mp hwr
          exact ⟨w,hw,by simpa [ha] using h⟩
def signMask (s : Bool) (w : ℕ) : ℕ := if s then sp0 (negN w) else sp0 w
theorem signMask_bit {s : Bool} {w i : ℕ} (hi : i < nP) (h : directed s w i) :
    (signMask s w).testBit i = true := by
  have h1 : i < nP+nP := by omega
  have h2 : nP+i < nP+nP := by omega
  cases s <;> simp_all [directed, signMask, sp0_bit, negN, allM, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
theorem sign_unsigned {s : Bool} {w i : ℕ} (hi : i < nP) (hb : Bounded w)
    (h : directed s w i) : (sp true w).testBit i = true := by
  rw [sp_bit hb true i hi]
  obtain ⟨h1,h2⟩ := h
  cases s <;> simp_all
def covers (x : ℕ) : Bool := Nat.beq (Nat.land fullM x) fullM
theorem covers_of {x : ℕ} (h : ∀ i < nP, x.testBit i = true) : covers x = true := by
  unfold covers
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  change ((2^nP-1) &&& x).testBit i = (2^nP-1).testBit i
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < nP
  · simp [hi,h i hi]
  · simp [hi]
def signSearch : List ℕ → ℕ → Bool
  | [], acc => covers acc
  | w :: ws, acc =>
    if covers (acc ||| cutN true (w :: ws)) then
      signSearch ws (acc ||| signMask false w) || signSearch ws (acc ||| signMask true w)
    else false
theorem signSearch_of (ws : List ℕ) (acc : ℕ) (s : ℕ → Bool) (hb : ∀ w ∈ ws, Bounded w)
    (h : ∀ i < nP, acc.testBit i = true ∨ ∃ w ∈ ws, directed (s w) w i) :
    signSearch ws acc = true := by
  induction ws generalizing acc with
  | nil => exact covers_of (by simpa using h)
  | cons w ws ih =>
    have hcut : covers (acc ||| cutN true (w :: ws)) = true := by
      apply covers_of
      intro i hi
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases h i hi with ha | ⟨v,hv,hd⟩
      · exact Or.inl ha
      · exact Or.inr ((cutN_bit _ _ _).mpr ⟨v,hv,sign_unsigned hi (hb _ hv) hd⟩)
    have hnext : signSearch ws (acc ||| signMask (s w) w) = true := by
      apply ih _ (fun v hv => hb v (List.mem_cons_of_mem _ hv))
      intro i hi
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases h i hi with ha | ⟨v,hv,hd⟩
      · exact Or.inl (Or.inl ha)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inl (Or.inr (signMask_bit hi hd))
        · exact Or.inr ⟨v,hv,hd⟩
    cases hw : s w <;> simp [signSearch,hcut,hw] at hnext ⊢ <;> simp [hnext]
theorem signSearch_tight (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : ws.length + notCount L = k + 1) : signSearch ws 0 = true := by
  obtain ⟨s,hs⟩ := oriented_of_tight L av ws k hav ht hl hn hm he
  exact signSearch_of ws 0 s (fun w hw => hav w ((hm w).mp hw).1) (fun i hi => Or.inr (hs i hi))
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def eligible (e t : ℕ) (ws : List ℕ) : Bool :=
  if e = 0 ∧ t ≠ 0 then signSearch ws 0 else true
theorem eligible_of_tight (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k e : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 1) : eligible e (notCount L) ws = true := by
  unfold eligible
  split
  · rename_i h
    exact signSearch_tight L av ws k hav ht hl hn hm (by omega)
  · rfl
def guarded_node : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, ws => isGoal ws
  | k + 1, t, e, ws =>
    if eligible e t ws then
      Bool.rec
        (let hasNot := Nat.ble 1 t
         let binRes := anyK (guarded_node k t) (kidsBin hasNot e ws)
         Bool.rec binRes
           (Bool.rec (anyK (guarded_node k (Nat.pred t)) (kidsUn (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
           hasNot)
        true (isGoal ws)
    else false
def guarded_root (k t e : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec
    (let hasNot := Nat.ble 1 t
     let binRes := anyK (guarded_node k t) (kidsBinRoot hasNot e ws)
     Bool.rec binRes
       (Bool.rec (anyK (guarded_node k (Nat.pred t)) (kidsUnRoot (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
       hasNot)
    true (isGoal ws)
theorem guarded_node_complete (k : ℕ) :
    ∀ (L : List Step) (av : Finset ℕ) (h : ℕ) (tl : List ℕ) (e : ℕ),
      (∀ u ∈ av, Bounded u) →
      tight fullM av L → normal av L → L.length ≤ k → (h :: tl).Nodup →
      (∀ v, v ∈ h :: tl ↔ v ∈ av ∧ used fullM L v) →
      e + (h :: tl).length + notCount L = k + 1 →
      (∀ g ∈ L.head?, g.uses h ∨ h ≤ g.out) →
      guarded_node k (notCount L) e (h :: tl) = true := by
  induction k with
  | zero =>
    intro L av h tl e _ hti _ hl hn hm _ _
    have hL : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst hL
    have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
    rw [e1]; exact isGoal_single
  | succ k ih =>
    intro L av h tl e hav hti hno hl hn hm he ho
    have hwB : ∀ u ∈ h :: tl, Bounded u := fun u hu => hav u ((hm u).mp hu).1
    rw [guarded_node, if_pos (eligible_of_tight L av (h :: tl) (k+1) e hav hti hl hn hm he)]
    change Bool.rec _ true (isGoal (h :: tl)) = true
    cases hg : isGoal (h :: tl)
    · dsimp only
      cases L with
      | nil =>
        have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
        rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
      | cons g L' =>
        cases g with
        | bi a b z =>
          have hnt : notCount (.bi a b z :: L') = notCount L' := by simp [notCount, Step.isNot]
          have hzB : Bounded z := by
            have hz' := hti.1.2.2.2.1
            simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
            rcases hz' with rfl | rfl
            · exact bounded_and (hav a hti.1.1)
            · exact bounded_or (hav a hti.1.1) (hav b hti.1.2.1)
          have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hzB
            · exact hav u hu'
          obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child_bi av a b z L' (h :: tl) e k hav hti
            (by simpa using hl) hn hm (by simp only [List.length_cons] at he ⊢; omega)
          have hord : a = h ∨ b = h ∨ h ≤ z := by
            rcases ho (.bi a b z) (by simp) with (r1 | r2) | r3
            · exact Or.inl r1.symm
            · exact Or.inr (Or.inl r2.symm)
            · exact Or.inr (Or.inr r3)
          obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsBin_hit (Nat.ble 1 (notCount L')) e h tl a b z ka kb
            hwB hzB hn ha hb hti.1.2.2.1 hti.1.2.2.2.1 hti.1.2.2.2.2 hord hz slack (fun kept hk => (hkept kept hk).1)
          obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
          have hbin : anyK (guarded_node k (notCount L')) (kidsBin (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hnt]
          cases hb : Nat.ble 1 (notCount L') <;> rw [hb] at hbin <;> simp [hbin]
        | un a z =>
          have hnt : notCount (.un a z :: L') = notCount L' + 1 := by simp [notCount, Step.isNot]; omega
          have hble1 : Nat.ble 1 (notCount (.un a z :: L')) = true := by
            rw [hnt]; exact Nat.ble_eq_true_of_le (by omega)
          have hpred : Nat.pred (notCount (.un a z :: L')) = notCount L' := by rw [hnt]; rfl
          have hzB : Bounded z := hti.1.2.1 ▸ bounded_negN (hav a hti.1.1)
          have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hzB
            · exact hav u hu'
          obtain ⟨ka, slack, ha, hz, hkept⟩ := step_child_un av a z L' (h :: tl) e k hav hti
            (by simpa using hl) hn hm (by simp only [List.length_cons] at he ⊢; omega)
          have hord : a = h ∨ h ≤ negN a := by
            rcases ho (.un a z) (by simp) with r1 | r2
            · exact Or.inl r1.symm
            · exact Or.inr (hti.1.2.1 ▸ r2)
          have hzEq : z = negN a := hti.1.2.1
          subst hzEq
          obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsUn_hit (Nat.ble 1 (notCount L')) e h tl a ka
            hwB hn ha hti.1.2.2 hord hz slack (fun kept hk => (hkept kept hk).1)
          obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
          have hun : anyK (guarded_node k (notCount L')) (kidsUn (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hble1, hpred]
          cases anyK (guarded_node k (notCount (.un a (negN a) :: L'))) (kidsBin true e (h :: tl))
          · exact hun
          · rfl
    · rfl
theorem guardedRoot_complete (k : ℕ) (L : List Step) (av : Finset ℕ) (ws : List ℕ) (e : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (hti : tight fullM av L) (hno : normal av L)
    (hl : L.length ≤ k + 1) (hn : ws.Nodup)
    (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 2) : guarded_root k (notCount L) e ws = true := by
  have hwB : ∀ u ∈ ws, Bounded u := fun u hu => hav u ((hm u).mp hu).1
  change Bool.rec _ true (isGoal ws) = true
  cases hg : isGoal ws
  · dsimp only
    cases L with
    | nil =>
      have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
      rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
    | cons g L' =>
      cases g with
      | bi a b z =>
        have hnt : notCount (.bi a b z :: L') = notCount L' := by simp [notCount, Step.isNot]
        have hzB : Bounded z := by
          have hz' := hti.1.2.2.2.1
          simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
          rcases hz' with rfl | rfl
          · exact bounded_and (hav a hti.1.1)
          · exact bounded_or (hav a hti.1.1) (hav b hti.1.2.1)
        have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hzB
          · exact hav u hu'
        obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child_bi av a b z L' ws e k hav hti
          (by simpa using hl) hn hm he
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsBinRoot_hit (Nat.ble 1 (notCount L')) e ws a b z ka kb
          hwB hzB hn ha hb hti.1.2.2.1 hti.1.2.2.2.1 hti.1.2.2.2.2 hz slack (fun kept hk => (hkept kept hk).1)
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        have hbin : anyK (guarded_node k (notCount L')) (kidsBinRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact guarded_node_complete k L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hnt]
        cases hb : Nat.ble 1 (notCount L') <;> rw [hb] at hbin <;> simp [hbin]
      | un a z =>
        have hnt : notCount (.un a z :: L') = notCount L' + 1 := by simp [notCount, Step.isNot]; omega
        have hble1 : Nat.ble 1 (notCount (.un a z :: L')) = true := by
          rw [hnt]; exact Nat.ble_eq_true_of_le (by omega)
        have hpred : Nat.pred (notCount (.un a z :: L')) = notCount L' := by rw [hnt]; rfl
        have hzB : Bounded z := hti.1.2.1 ▸ bounded_negN (hav a hti.1.1)
        have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hzB
          · exact hav u hu'
        obtain ⟨ka, slack, ha, hz, hkept⟩ := step_child_un av a z L' ws e k hav hti
          (by simpa using hl) hn hm he
        have hzEq : z = negN a := hti.1.2.1
        subst hzEq
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsUnRoot_hit (Nat.ble 1 (notCount L')) e ws a ka
          hwB hn ha hti.1.2.2 hz slack (fun kept hk => (hkept kept hk).1)
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        have hun : anyK (guarded_node k (notCount L')) (kidsUnRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact guarded_node_complete k L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hble1, hpred]
        cases anyK (guarded_node k (notCount (.un a (negN a) :: L'))) (kidsBinRoot true e ws)
        · exact hun
        · rfl
  · rfl
theorem extract_guarded (k : ℕ) (inp : List ℕ) (hnd : inp.Nodup) (hinpB : ∀ u ∈ inp, Bounded u)
    (L : List Step) (hrun : run fullM inp.toFinset L) (hlen : L.length ≤ k + 1) :
    ∃ (ws : List ℕ) (t : ℕ),
      ws.Sublist inp ∧ ws.length + t ≤ k + 2 ∧ t ≤ notCount L ∧
      cutFull (Nat.ble 1 t) ws = true ∧
      guarded_root k t (k + 2 - ws.length - t) ws = true := by
  classical
  obtain ⟨L1, hl1, hn1, ht1⟩ := tighten fullM L inp.toFinset hrun
  obtain ⟨L2, hl2, hn2, ht2, hno2⟩ := sort_normal_tight fullM L1 inp.toFinset ht1
  have havB : ∀ u ∈ inp.toFinset, Bounded u := fun u hu => hinpB u (List.mem_toFinset.mp hu)
  let ws := inp.filter (fun v => decide (used fullM L2 v))
  have hsub : ws.Sublist inp := List.filter_sublist
  have hwsnd : ws.Nodup := hnd.filter _
  have hwsmem : ∀ v, v ∈ ws ↔ v ∈ inp.toFinset ∧ used fullM L2 v := by
    intro v; simp [ws]
  have hwsB : ∀ u ∈ ws, Bounded u := fun u hu => hinpB u (hsub.subset hu)
  have hcard : ws.length + notCount L2 ≤ L2.length + 1 :=
    frontier_card fullM L2 inp.toFinset ws ht2 hwsnd (fun v hv => (hwsmem v).mp hv)
  have hcut : cutFull (Nat.ble 1 (notCount L2)) ws = true := by
    apply cutFull_of _ ws hwsB
    intro i hi
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L2 inp.toFinset havB (run_of_tight fullM L2 _ ht2)
    exact ⟨w, (hwsmem w).mpr ⟨hw, hu⟩, hb⟩
  refine ⟨ws, notCount L2, hsub, by omega, by omega, hcut, ?_⟩
  exact guardedRoot_complete k L2 inp.toFinset ws (k + 2 - ws.length - notCount L2) havB ht2 hno2
    (by omega) hwsnd hwsmem (by omega)
end Dec01Guarded
namespace Dec01GridOrdered
open ColourReflection PEqualNP.CircuitLowerBounds BaseCircuit
structure Samples (d : Nat) (rows : List Nat) : Prop where
  len : rows.length = nP + nP
  valid : ∀ r ∈ rows, d.testBit r = true
theorem proj_mask {d rs} (s : Samples d rs) (w : Nat) : projBit rs (w &&& d) = projBit rs w := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi,Nat.testBit_and,s.valid rs[i] (List.getElem_mem hi)]
  · simp [hi]
theorem project_zero (rs : List Nat) : projBit rs 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [projBit_testBit]
theorem project_ones {d rs} (s : Samples d rs) : projBit rs d = allM := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, allM, Nat.testBit_two_pow_sub_one, ← s.len]
  by_cases hi : i < rs.length
  · simp [hi,s.valid rs[i] (List.getElem_mem hi)]
  · simp [hi]
theorem proj_avail {d rs} (s : Samples d rs) {bank words : List Nat}
    (h0 : 0 ∈ words) (h1 : allM ∈ words) (hb : ∀ x ∈ bank, projBit rs x ∈ words) {a : Nat}
    (ha : Avail d bank a) : projBit rs a ∈ words := by
  rcases ha with (hz | ho) | ⟨v,hv,he⟩
  · rwa [← proj_mask s a,hz,project_zero]
  · rwa [← proj_mask s a,ho,project_ones s]
  · rw [← proj_mask s a,← he,proj_mask s v]
    exact hb v hv
theorem address {w : Nat} {ws : List Nat} (h : w ∈ ws) : ∃ i, ws.getD i 0 = w := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using eq⟩
end Dec01GridOrdered
namespace SixForcedCut
open ColourReflection
abbrev Evidence := Nat × Nat × Nat
def valid (xs : List Nat) (T d : Nat) (e : Evidence) : Prop :=
  mask256.testBit e.2.1 = true ∧ mask256.testBit e.2.2 = true ∧
  T.testBit e.2.1 ≠ T.testBit e.2.2 ∧
  (xs.filter (fun w => w.testBit e.2.1 != w.testBit e.2.2)) = [e.1] ∧
  isConstB d e.1 = true
instance (xs : List Nat) (T d : Nat) (e : Evidence) : Decidable (valid xs T d e) := by
  unfold valid; infer_instance
theorem necessary {xs : List Nat} {T d : Nat} {e : Evidence}
    (h : valid xs T d e) {s : Nat} {ws : List Nat} (r : RunD mask256 T s ws)
    (sub : ∀ w ∈ ws, w ∈ xs) : e.1 ∈ ws := by
  by_contra absent
  apply h.2.2.1
  apply runD_bits (Nat.and_self _) r _ _ h.1 h.2.1
  intro w hw
  by_contra hdiff
  have hf : w ∈ xs.filter (fun x => x.testBit e.2.1 != x.testBit e.2.2) :=
    List.mem_filter.mpr ⟨sub w hw, bne_iff_ne.mpr hdiff⟩
  rw [h.2.2.2.1] at hf
  exact absent ((List.mem_singleton.mp hf) ▸ hw)
end SixForcedCut
namespace SixMonoOrder
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def bitBelow (a b : Bool) : Prop := a = true → b = true
abbrev below := List.Forall₂ bitBelow
theorem getBelow {xs ys : List Bool} (h : below xs ys) (i : Nat) :
    bitBelow (xs.getD i false) (ys.getD i false) := by
  induction h generalizing i with
  | nil => simp [bitBelow]
  | cons hx _ ih =>
    cases i with
    | zero => exact hx
    | succ n => exact ih n
theorem gateBelow (g : Gate) (op : g.op = .and ∨ g.op = .or)
    {xs ys : List Bool} (h : below xs ys) :
    bitBelow (g.op.eval (g.inputs.map fun i => xs.getD i false))
      (g.op.eval (g.inputs.map fun i => ys.getD i false)) := by
  rcases op with hAnd | hOr
  · simp only [hAnd,GateOp.eval,bitBelow,List.all_map,Function.comp_def,id,List.all_eq_true]
    intro old i hi
    exact getBelow h i (old i hi)
  · simp only [hOr,GateOp.eval,bitBelow,List.any_map,Function.comp_def,id,List.any_eq_true]
    rintro ⟨i,hi,old⟩
    exact ⟨i,hi,getBelow h i old⟩
theorem gatesBelow (gs : List Gate) (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {xs ys : List Bool} (h : below xs ys) :
    below (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs)
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) ys) := by
  induction gs generalizing xs ys with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun g' hg => ops g' (List.mem_cons_of_mem _ hg))
    exact List.rel_append h (.cons (gateBelow g (ops g (by simp)) h) .nil)
theorem circuitBelow (C : Circuit) (mono : Monotone2 C) {xs ys : List Bool} (h : below xs ys) :
    bitBelow (C.eval xs) (C.eval ys) := by
  apply getBelow (gatesBelow C.gates _ h)
  intro g hg
  simpa using (mono g hg).1
end SixMonoOrder
namespace Six124299Extended
open ColourReflection PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents SixMonoOrder
def xs : List Nat := [(0x5bbcb77b84225844 <<< 192) ||| (0xb12cb708962596e2 <<< 128) ||| (0x596e588401611258 <<< 64) ||| 0x896200100000003f, 0x2000000fc0, (0xaddd5bbd8844a889 <<< 192) ||| (0x52555b112a4aab64 <<< 128) ||| (0xaab6a9084aa224a8 <<< 64) ||| 0x12a400400003f000, (0x36ee6dde90893112 <<< 192) ||| (0x649a6d224c934da9 <<< 128) ||| (0x34db321094c40131 <<< 64) ||| 0x24c8008000fc0000, (0xc7778eef2111c223 <<< 192) ||| (0x88e38e44711c71d1 <<< 128) ||| (0xc71dc421270849c2 <<< 64) ||| 0x471001003f000000, (0xf87bf0f7c21e043c <<< 192) ||| (0xf03f08781e07e1e <<< 128) ||| (0x7e1f84238108e04 <<< 64) ||| 0x781e020fc0000000, (0xff83ff0783e007c0 <<< 192) ||| (0xffc00f801ff801f <<< 128) ||| (0xf801f803c000f007 <<< 64) ||| 0x801e040041041041, 0x80082082082, (0x3fff87c0007ff <<< 192) ||| (0xf00000fffe00001f <<< 128) ||| (0xfffe007c001f0007 <<< 64) ||| 0xffe0100104104104, 0x200208208208, (0xfffc00007ffff800 <<< 192) ||| (0xffffffffe0 <<< 128) ||| (0x780001ffff8 <<< 64) ||| 0x400410410410, (0x7fffffff <<< 192) ||| (0xffffff0000000000 <<< 128) ||| (0x7ffffe00000 <<< 64) ||| 0x800820820820]
def T : Nat := (0xffffffffffffffff <<< 192) ||| (0xffffffffffffffff <<< 128) ||| (0xffffffffffffffff <<< 64) ||| 0xfffe0001f4bb8014
def rows : List Nat := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 0, 1, 2, 3, 4, 5, 0, 0, 1, 0, 1, 0, 0, 5, 5, 5, 5, 0, 0, 3, 0, 4, 3, 0, 5, 3, 4, 0, 3, 4, 5, 0, 0, 2, 0, 2, 4, 0, 2, 4, 0, 2, 4, 5, 0, 2, 3, 4, 5, 2, 3, 2, 4, 2, 3, 2, 3, 4, 2, 3, 4, 5, 0, 2, 3, 4, 5, 0, 2, 3, 4, 5, 5, 5, 5, 5, 5, 0, 0, 0, 3, 0, 0, 3, 0, 4, 3, 0, 0, 3, 0, 4, 3, 0, 5, 3, 4, 0, 0, 0, 2, 0, 0, 2, 0, 2, 4, 0, 0, 2, 0, 2, 4, 0, 2, 5, 4, 0, 0, 2, 0, 2, 3, 0, 2, 3, 4, 0, 2, 3, 4, 5, 2, 2, 3, 2, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 5, 2, 3, 4, 0, 0, 2, 0, 2, 3, 0, 2, 3, 4, 0, 2, 3, 4, 5, 0, 0, 2, 0, 2, 3, 0, 2, 3, 4, 0, 2, 3, 4, 5, 0, 2, 3, 4, 5, 5, 5, 5, 5, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 3, 0, 4, 3, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2]
def cols : List Nat := [0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 3, 0, 1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 2, 4, 2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 2, 5, 2, 2, 2, 4, 4, 5, 4, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 2, 2, 4, 2, 4, 2, 2, 4, 2, 2, 2, 4, 2, 2, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 2, 2, 5, 2, 5, 2, 2, 5, 2, 2, 2, 5, 2, 2, 0, 4, 4, 4, 4, 4, 5, 4, 4, 5, 4, 4, 4, 5, 4, 0, 2, 4, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
def rOf (n : Fin 256) : Fin 6 := Fin.ofNat 6 (rows.getD n.val 0)
def cOf (n : Fin 256) : Fin 6 := Fin.ofNat 6 (cols.getD n.val 0)
def boardFn (i j : Fin 6) := Nat.testBit 8400896020 (6*i.val+j.val)
def point (i : Fin 256) := xs.map (·.testBit i.val)
local instance (a b : Bool) : Decidable (bitBelow a b) := inferInstanceAs (Decidable (a = true → b = true))
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem anchored : ∀ n : Fin 256,
    boardFn (rOf n) (cOf n) = T.testBit n.val ∧
    (if T.testBit n.val then below (oneEach (rOf n) (cOf n)) (point n)
     else below (point n) (oneEach (rOf n) (cOf n))) := by decide +kernel
theorem answer (C : Circuit) (hm : Monotone2 C) (rep : Represents boardFn C) (n : Fin 256) :
    C.eval (point n) = T.testBit n.val := by
  obtain ⟨h,order⟩ := anchored n
  have hc := (rep (rOf n) (cOf n)).trans h
  cases hv : T.testBit n.val with
  | true =>
    rw [hv] at hc order
    exact circuitBelow C hm order hc
  | false =>
    rw [hv] at hc order
    cases hval : C.eval (point n) with
    | false => rfl
    | true => exact absurd (circuitBelow C hm order hval) (by rw [hc]; decide)
theorem allowed (C : Circuit) (hm : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨op,hgates⟩ := hm g hg
  refine ⟨?_, hgates⟩
  simp at op ⊢
  tauto
end Six124299Extended
namespace SixCertB
open BaseCircuit ColourReflection Six124299Extended
def domain : Nat := 0x1d7dd75d75035
def roots : List Nat := [0x1000000035, 0x4000035000, 0x8000d40000, 0x10035000000, 0x20d40000000, 0x40041041001, 0x100104104004, 0x400410410010, 0x800820820020]
end SixCertB
namespace SixLower15
open Six124299Extended SixForcedCut ColourReflection PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Represents
def forced : List Evidence := [(0x80082082082, 39, 19), (0x200208208208, 38, 15)]
end SixLower15
namespace Dec01OrderedSplit
open BaseCircuit
theorem blockOne {f : Nat → List Nat → Bool} {xs : List (Nat × List Nat)} {i e : Nat} {ws : List Nat}
    (lookup : (xs.drop i).head? = some (e,ws)) (closed : f e ws = false) :
    anyK f ((xs.drop i).take 1) = false := by
  cases hl : xs.drop i with
  | nil => simp [hl] at lookup
  | cons p ps =>
    simp only [hl,List.head?_cons,Option.some.injEq] at lookup
    subst p
    simpa [anyK,closed]
end Dec01OrderedSplit
namespace SixMonotone
open ColourReflection PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
inductive MRun (d y : Nat) : Nat → List Nat → Prop where
  | done : MRun d y 0 [y]
  | perm {s xs zs} : xs.Perm zs → MRun d y s xs → MRun d y s zs
  | two {s a b r} (c ka kb : Bool) :
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      MRun d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      MRun d y (s+1) (a :: b :: r)
theorem MRun.asRun {d y s ws} (h : MRun d y s ws) : RunD d y s ws := by
  induction h with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm hp ih
  | two c a b hz hd hn _ ih => exact Run.two c a b hz hd hn ih
def MReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p+1, bank => False ∨
      ∃ b a c op, bank = binD d op a c :: b ∧ MReach d roots p b ∧ Avail d b a ∧ Avail d b c
def MLower (d : Nat) (roots : List Nat) (T k : Nat) : Prop :=
  ∀ p bank, MReach d roots p bank → Avail d bank T → k ≤ p
theorem contractM {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : MRun d1 T s ws) {roots p bank}
    (hp : MReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, MReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : MReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
theorem pullM {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : MRun d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ MRun d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : MRun d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact MRun.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := MRun.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : MRun d Y (k + 1) (a' :: c' :: tail) := MRun.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩
theorem extractMAux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : MReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → MRun d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ MRun d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with impossible | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · contradiction
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pullM hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
theorem extractM {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : MReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ MRun d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := extractMAux hd hr (List.nodup_singleton _) hprop hsub MRun.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩
theorem executeM (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), MReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ MReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ MReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩
open ColourReflection BaseCircuit
theorem tightRun (L : List Step) (av : Finset Nat) (ws : List Nat)
    (bound : ∀ v ∈ av, Bounded v) (tightL : tight fullM av L) (zero : notCount L = 0)
    (nd : ws.Nodup) (mem : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v) :
    MRun allM fullM L.length ws := by
  induction L generalizing av ws with
  | nil =>
    have e := single_of nd ((mem fullM).mpr ⟨tightL,rfl⟩) (fun v hv => ((mem v).mp hv).2)
    rw [e]; exact .done
  | cons g L ih =>
    cases g with
    | un a z => simp [notCount,Step.isNot] at zero
    | bi a b z =>
      have card := frontier_card fullM (.bi a b z :: L) av ws tightL nd (fun v hv => (mem v).mp hv)
      let e := L.length + 2 - ws.length
      have balance : e+ws.length+notCount (.bi a b z :: L) = L.length+2 := by
        simp only [List.length_cons] at card
        unfold e; omega
      obtain ⟨ka,kb,_,ha,hb,hz,hkept⟩ :=
        step_child_bi av a b z L ws e L.length bound tightL (Nat.le_refl _) nd mem balance
      have hab : a ≠ b := tightL.1.2.2.1
      have hb' : b ∈ ws.erase a := nd.mem_erase_iff.mpr ⟨Ne.symm hab,hb⟩
      let rest := (ws.erase a).erase b
      have p : ws.Perm (a::b::rest) :=
        (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
      have kr : ∀ v, v ∈ kept ka a (kept kb b rest) ↔
          (v ∈ ws ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true) := by
        intro v
        simp only [mem_kept,rest,(nd.erase a).mem_erase_iff,nd.mem_erase_iff]
        tauto
      have nr : rest.Nodup := (nd.erase _).erase _
      have absentB : b ∉ rest := (nd.erase a).not_mem_erase
      have absentA : a ∉ kept kb b rest := by
        rw [mem_kept]; rintro (h | h)
        · exact hab h.2
        · exact nd.not_mem_erase (List.mem_of_mem_erase h)
      have keptND := nodup_kept ka a _ (nodup_kept kb b rest nr absentB) absentA
      obtain ⟨_,newND,newMem⟩ := hkept (kept ka a (kept kb b rest)) kr
      have ops := tightL.1.2.2.2.1
      simp only [opsN,List.mem_cons,List.not_mem_nil,or_false] at ops
      have haB := bound a tightL.1.1
      have hbB := bound b tightL.1.2.1
      obtain ⟨hzB,c,eq⟩ : Bounded z ∧ ∃ c : Bool, (if c then andD allM a b else orD allM a b) = z := by
        rcases ops with rfl | rfl
        · exact ⟨bounded_and haB,true,bounded_and haB⟩
        · exact ⟨bounded_or haB hbB,false,bounded_or haB hbB⟩
      have inc : ∀ v ∈ insert z av, Bounded v := by
        intro v hv; rcases Finset.mem_insert.mp hv with rfl | h
        · exact hzB
        · exact bound v h
      have step := ih (insert z av) _ inc tightL.2.2.2
        (by simpa only [notCount,Step.isNot,Nat.zero_add] using zero) (newND keptND) newMem
      apply MRun.perm p.symm
      apply MRun.two c ka kb
      · rw [eq]; exact tightL.1.2.2.2.2.1
      · rw [eq]; exact tightL.1.2.2.2.2.2
      · rw [eq]; exact fun h => hz (p.mem_iff.mpr h)
      · rwa [eq]
open ColourReflection PEqualNP.CircuitLowerBounds BaseCircuit Dec01Guarded Dec01GridOrdered
def AllowedM (g : Gate) := (g.op = .and ∨ g.op = .or ∨ (false = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2
theorem realiseM {d : Nat} {rs roots : List Nat} (s : Samples d rs) (hd : d &&& mask256 = d) {p bank}
    (h : MReach d roots p bank) :
    ∃ gs : List Gate, gs.length = p ∧ (∀ g ∈ gs, AllowedM g) ∧
      ∀ a, Avail d bank a → projBit rs a ∈ evalGates gs (roots.map (projBit rs) ++ [0,allM]) := by
  let raw := roots.map (projBit rs) ++ [0,allM]
  induction p generalizing bank with
  | zero =>
    subst bank
    refine ⟨[], rfl, by simp, fun a ha => proj_avail s (by simp [evalGates]) (by simp [evalGates]) ?_ ha⟩
    intro x hx
    simp [evalGates, List.mem_map_of_mem hx]
  | succ p ih =>
    have extend (b : List Nat) (a : Nat) (gs : List Gate) (g : Gate)
        (hlen : gs.length = p) (old : ∀ z ∈ gs, AllowedM z) (new : AllowedM g)
        (sup : ∀ x, Avail d b x → projBit rs x ∈ evalGates gs raw)
        (val : evalGate (evalGates gs raw) g = projBit rs a) :
        ∃ gs' : List Gate, gs'.length = p+1 ∧ (∀ z ∈ gs', AllowedM z) ∧
          ∀ x, Avail d (a::b) x → projBit rs x ∈ evalGates gs' raw := by
      let oldWords := evalGates gs raw
      have newWords : evalGates (gs ++ [g]) raw = oldWords ++ [projBit rs a] := by
        simpa only [evalGates,List.foldl_append,List.foldl_cons,List.foldl_nil,oldWords] using
          congrArg (fun v => evalGates gs raw ++ [v]) val
      have hz : (0:Nat) ∈ oldWords := by
        have := sup 0 (.inl (.inl (Nat.zero_and _)))
        simpa [project_zero] using this
      have ho : allM ∈ oldWords := by
        have := sup d (.inl (.inr (Nat.and_self _)))
        simpa [project_ones s] using this
      refine ⟨gs ++ [g], by simp [hlen], ?_, ?_⟩
      · intro z hz; rcases List.mem_append.mp hz with hh | hh
        · exact old z hh
        · simpa [List.mem_singleton.mp hh] using new
      · intro x hx; rw [newWords]
        apply proj_avail s (List.mem_append_left _ hz) (List.mem_append_left _ ho) _ hx
        intro u hu; rcases List.mem_cons.mp hu with rfl | hm
        · exact List.mem_append_right _ (by simp)
        · exact List.mem_append_left _ (sup u (.inr ⟨u,hm,rfl⟩))
    rcases h with impossible | ⟨b,a,c,op,rfl,hp,ha,hc⟩
    · contradiction
    · obtain ⟨gs,hl,ok,sup⟩ := ih hp
      obtain ⟨i,hi⟩ := address (sup a ha)
      obtain ⟨j,hj⟩ := address (sup c hc)
      cases op
      · apply extend b _ gs ⟨.and,[i,j]⟩ hl ok (by simp [AllowedM]) sup
        change ((evalGates gs raw).getD i 0 &&& (evalGates gs raw).getD j 0) = projBit rs (andD d a c)
        rw [hi,hj,projBit_andD s.valid]
      · apply extend b _ gs ⟨.or,[i,j]⟩ hl ok (by simp [AllowedM]) sup
        change ((evalGates gs raw).getD i 0 ||| (evalGates gs raw).getD j 0) = projBit rs (orD d a c)
        rw [hi,hj,projBit_orD s.valid]
theorem monoGuardedLower {d T k : Nat} {rs roots inp : List Nat} (s : Samples d rs) (hd : d &&& mask256 = d)
    (hR : roots.map (projBit rs) = inp) (hT : projBit rs T = fullM)
    (nd : inp.Nodup) (bounded : ∀ x ∈ inp, Bounded x)
    (checks : ∀ ws ∈ inp.sublists, (decide (ws.length ≤ k+2) && cutFull false ws) = true → guarded_root k 0 (k+2-ws.length) ws = false) : MLower d roots T (k+2) := by
  intro p bank hr ha
  by_contra! small
  obtain ⟨gs,hl,hop,sup⟩ := realiseM s hd hr
  obtain ⟨i,hi⟩ := address (sup T ha)
  rw [hR,hT] at hi
  have boundRaw : ∀ x ∈ inp ++ [0,allM], Bounded x := by
    intro x h; rcases List.mem_append.mp h with hx | hx
    · exact bounded x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact bounded_zero
      · exact bounded_allM
  have held : ∀ x ∈ inp ++ [0,allM], holds inp.toFinset x := by
    intro x h; rcases List.mem_append.mp h with h | h
    · exact .inr (.inr (List.mem_toFinset.mpr h))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      exact h.imp_right Or.inl
  obtain ⟨L,hlen,zero,run⟩ := compile_all (by decide) false gs i _ _ hop boundRaw held hi
  obtain ⟨ws,t,hsub,hcard,ht,hcut,hit⟩ := extract_guarded k inp nd bounded L run (by omega)
  have nt := zero rfl
  have ht0 : t = 0 := by omega
  subst t
  change cutFull false ws = true at hcut
  have no := checks ws (List.mem_sublists.mpr hsub) (by simpa using And.intro hcard hcut)
  simp only [Nat.sub_zero] at hit
  rw [no] at hit; contradiction
open BaseCircuit Dec01Guarded
abbrev Guard := Nat → List Nat → Bool
def Safe (G : Guard) : Prop :=
  ∀ {s cap ws}, s ≤ cap → MRun allM fullM s ws → G cap ws = false
def keepStep (G : Guard) (k e t : Nat) (ws : List Nat) :=
  eligible e t ws && (t != 0 || !(G k ws))
theorem keepStep_of_tight (G : Guard) (safe : Safe G) (L : List Step) (av : Finset ℕ)
    (ws : List ℕ) (k e : ℕ) (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L)
    (hl : L.length ≤ k) (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 1) : keepStep G k e (notCount L) ws = true := by
  have h := eligible_of_tight L av ws k e hav ht hl hn hm he
  by_cases hz : notCount L = 0
  · have close := safe hl (tightRun L av ws hav ht hz hn hm)
    simp only [keepStep,h,close,Bool.not_false,Bool.or_true,Bool.and_true]
  · simpa [keepStep,h,hz]
def cutNode (G : Guard) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, ws => isGoal ws
  | k + 1, t, e, ws =>
    if keepStep G (k+1) e t ws then
      Bool.rec
        (let hasNot := Nat.ble 1 t
         let binRes := anyK (cutNode G k t) (kidsBin hasNot e ws)
         Bool.rec binRes
           (Bool.rec (anyK (cutNode G k (Nat.pred t)) (kidsUn (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
           hasNot)
        true (isGoal ws)
    else false
def cutRoot (G : Guard) (k t e : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec
    (let hasNot := Nat.ble 1 t
     let binRes := anyK (cutNode G k t) (kidsBinRoot hasNot e ws)
     Bool.rec binRes
       (Bool.rec (anyK (cutNode G k (Nat.pred t)) (kidsUnRoot (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
       hasNot)
    true (isGoal ws)
theorem cutNodeComplete (G : Guard) (safe : Safe G) (k : ℕ) :
    ∀ (L : List Step) (av : Finset ℕ) (h : ℕ) (tl : List ℕ) (e : ℕ),
      (∀ u ∈ av, Bounded u) →
      tight fullM av L → normal av L → L.length ≤ k → (h :: tl).Nodup →
      (∀ v, v ∈ h :: tl ↔ v ∈ av ∧ used fullM L v) →
      e + (h :: tl).length + notCount L = k + 1 →
      (∀ g ∈ L.head?, g.uses h ∨ h ≤ g.out) →
      cutNode G k (notCount L) e (h :: tl) = true := by
  induction k with
  | zero =>
    intro L av h tl e _ hti _ hl hn hm _ _
    have hL : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst hL
    have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
    rw [e1]; exact isGoal_single
  | succ k ih =>
    intro L av h tl e hav hti hno hl hn hm he ho
    have hwB : ∀ u ∈ h :: tl, Bounded u := fun u hu => hav u ((hm u).mp hu).1
    rw [cutNode, if_pos (keepStep_of_tight G safe L av (h :: tl) (k+1) e hav hti hl hn hm he)]
    change Bool.rec _ true (isGoal (h :: tl)) = true
    cases hg : isGoal (h :: tl)
    · dsimp only
      cases L with
      | nil =>
        have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
        rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
      | cons g L' =>
        cases g with
        | bi a b z =>
          have hnt : notCount (.bi a b z :: L') = notCount L' := by simp [notCount, Step.isNot]
          have hzB : Bounded z := by
            have hz' := hti.1.2.2.2.1
            simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
            rcases hz' with rfl | rfl
            · exact bounded_and (hav a hti.1.1)
            · exact bounded_or (hav a hti.1.1) (hav b hti.1.2.1)
          have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hzB
            · exact hav u hu'
          obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child_bi av a b z L' (h :: tl) e k hav hti
            (by simpa using hl) hn hm (by simp only [List.length_cons] at he ⊢; omega)
          have hord : a = h ∨ b = h ∨ h ≤ z := by
            rcases ho (.bi a b z) (by simp) with (r1 | r2) | r3
            · exact Or.inl r1.symm
            · exact Or.inr (Or.inl r2.symm)
            · exact Or.inr (Or.inr r3)
          obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsBin_hit (Nat.ble 1 (notCount L')) e h tl a b z ka kb
            hwB hzB hn ha hb hti.1.2.2.1 hti.1.2.2.2.1 hti.1.2.2.2.2 hord hz slack (fun kept hk => (hkept kept hk).1)
          obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
          have hbin : anyK (cutNode G k (notCount L')) (kidsBin (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hnt]
          cases hb : Nat.ble 1 (notCount L') <;> rw [hb] at hbin <;> simp [hbin]
        | un a z =>
          have hnt : notCount (.un a z :: L') = notCount L' + 1 := by simp [notCount, Step.isNot]; omega
          have hble1 : Nat.ble 1 (notCount (.un a z :: L')) = true := by
            rw [hnt]; exact Nat.ble_eq_true_of_le (by omega)
          have hpred : Nat.pred (notCount (.un a z :: L')) = notCount L' := by rw [hnt]; rfl
          have hzB : Bounded z := hti.1.2.1 ▸ bounded_negN (hav a hti.1.1)
          have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hzB
            · exact hav u hu'
          obtain ⟨ka, slack, ha, hz, hkept⟩ := step_child_un av a z L' (h :: tl) e k hav hti
            (by simpa using hl) hn hm (by simp only [List.length_cons] at he ⊢; omega)
          have hord : a = h ∨ h ≤ negN a := by
            rcases ho (.un a z) (by simp) with r1 | r2
            · exact Or.inl r1.symm
            · exact Or.inr (hti.1.2.1 ▸ r2)
          have hzEq : z = negN a := hti.1.2.1
          subst hzEq
          obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsUn_hit (Nat.ble 1 (notCount L')) e h tl a ka
            hwB hn ha hti.1.2.2 hord hz slack (fun kept hk => (hkept kept hk).1)
          obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
          have hun : anyK (cutNode G k (notCount L')) (kidsUn (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hble1, hpred]
          cases anyK (cutNode G k (notCount (.un a (negN a) :: L'))) (kidsBin true e (h :: tl))
          · exact hun
          · rfl
    · rfl
theorem cutRootComplete (G : Guard) (safe : Safe G) (k : ℕ) (L : List Step) (av : Finset ℕ) (ws : List ℕ) (e : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (hti : tight fullM av L) (hno : normal av L)
    (hl : L.length ≤ k + 1) (hn : ws.Nodup)
    (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 2) : cutRoot G k (notCount L) e ws = true := by
  have hwB : ∀ u ∈ ws, Bounded u := fun u hu => hav u ((hm u).mp hu).1
  change Bool.rec _ true (isGoal ws) = true
  cases hg : isGoal ws
  · dsimp only
    cases L with
    | nil =>
      have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
      rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
    | cons g L' =>
      cases g with
      | bi a b z =>
        have hnt : notCount (.bi a b z :: L') = notCount L' := by simp [notCount, Step.isNot]
        have hzB : Bounded z := by
          have hz' := hti.1.2.2.2.1
          simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
          rcases hz' with rfl | rfl
          · exact bounded_and (hav a hti.1.1)
          · exact bounded_or (hav a hti.1.1) (hav b hti.1.2.1)
        have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hzB
          · exact hav u hu'
        obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child_bi av a b z L' ws e k hav hti
          (by simpa using hl) hn hm he
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsBinRoot_hit (Nat.ble 1 (notCount L')) e ws a b z ka kb
          hwB hzB hn ha hb hti.1.2.2.1 hti.1.2.2.2.1 hti.1.2.2.2.2 hz slack (fun kept hk => (hkept kept hk).1)
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        have hbin : anyK (cutNode G k (notCount L')) (kidsBinRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact cutNodeComplete G safe k L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hnt]
        cases hb : Nat.ble 1 (notCount L') <;> rw [hb] at hbin <;> simp [hbin]
      | un a z =>
        have hnt : notCount (.un a z :: L') = notCount L' + 1 := by simp [notCount, Step.isNot]; omega
        have hble1 : Nat.ble 1 (notCount (.un a z :: L')) = true := by
          rw [hnt]; exact Nat.ble_eq_true_of_le (by omega)
        have hpred : Nat.pred (notCount (.un a z :: L')) = notCount L' := by rw [hnt]; rfl
        have hzB : Bounded z := hti.1.2.1 ▸ bounded_negN (hav a hti.1.1)
        have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hzB
          · exact hav u hu'
        obtain ⟨ka, slack, ha, hz, hkept⟩ := step_child_un av a z L' ws e k hav hti
          (by simpa using hl) hn hm he
        have hzEq : z = negN a := hti.1.2.1
        subst hzEq
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsUnRoot_hit (Nat.ble 1 (notCount L')) e ws a ka
          hwB hn ha hti.1.2.2 hz slack (fun kept hk => (hkept kept hk).1)
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        have hun : anyK (cutNode G k (notCount L')) (kidsUnRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact cutNodeComplete G safe k L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hble1, hpred]
        cases anyK (cutNode G k (notCount (.un a (negN a) :: L'))) (kidsBinRoot true e ws)
        · exact hun
        · rfl
  · rfl
theorem extractCut (G : Guard) (safe : Safe G) (k : ℕ) (inp : List ℕ) (hnd : inp.Nodup) (hinpB : ∀ u ∈ inp, Bounded u)
    (L : List Step) (hrun : run fullM inp.toFinset L) (hlen : L.length ≤ k + 1) :
    ∃ (ws : List ℕ) (t : ℕ),
      ws.Sublist inp ∧ ws.length + t ≤ k + 2 ∧ t ≤ notCount L ∧
      cutFull (Nat.ble 1 t) ws = true ∧
      cutRoot G k t (k + 2 - ws.length - t) ws = true := by
  classical
  obtain ⟨L1, hl1, hn1, ht1⟩ := tighten fullM L inp.toFinset hrun
  obtain ⟨L2, hl2, hn2, ht2, hno2⟩ := sort_normal_tight fullM L1 inp.toFinset ht1
  have havB : ∀ u ∈ inp.toFinset, Bounded u := fun u hu => hinpB u (List.mem_toFinset.mp hu)
  let ws := inp.filter (fun v => decide (used fullM L2 v))
  have hsub : ws.Sublist inp := List.filter_sublist
  have hwsnd : ws.Nodup := hnd.filter _
  have hwsmem : ∀ v, v ∈ ws ↔ v ∈ inp.toFinset ∧ used fullM L2 v := by
    intro v; simp [ws]
  have hwsB : ∀ u ∈ ws, Bounded u := fun u hu => hinpB u (hsub.subset hu)
  have hcard : ws.length + notCount L2 ≤ L2.length + 1 :=
    frontier_card fullM L2 inp.toFinset ws ht2 hwsnd (fun v hv => (hwsmem v).mp hv)
  have hcut : cutFull (Nat.ble 1 (notCount L2)) ws = true := by
    apply cutFull_of _ ws hwsB
    intro i hi
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L2 inp.toFinset havB (run_of_tight fullM L2 _ ht2)
    exact ⟨w, (hwsmem w).mpr ⟨hw, hu⟩, hb⟩
  refine ⟨ws, notCount L2, hsub, by omega, by omega, hcut, ?_⟩
  exact cutRootComplete G safe k L2 inp.toFinset ws (k + 2 - ws.length - notCount L2) havB ht2 hno2
    (by omega) hwsnd hwsmem (by omega)
open ColourReflection Dec01GridOrdered
theorem monoCutLower (G : Guard) (safe : Safe G) {d T k : Nat} {rs roots inp : List Nat} (s : Samples d rs) (hd : d &&& mask256 = d)
    (hR : roots.map (projBit rs) = inp) (hT : projBit rs T = fullM)
    (nd : inp.Nodup) (bounded : ∀ x ∈ inp, Bounded x)
    (checks : ∀ ws ∈ inp.sublists, (decide (ws.length ≤ k+2) && cutFull false ws) = true → cutRoot G k 0 (k+2-ws.length) ws = false) : MLower d roots T (k+2) := by
  intro p bank hr ha
  by_contra! small
  obtain ⟨gs,hl,hop,sup⟩ := realiseM s hd hr
  obtain ⟨i,hi⟩ := address (sup T ha)
  rw [hR,hT] at hi
  have boundRaw : ∀ x ∈ inp ++ [0,allM], Bounded x := by
    intro x h; rcases List.mem_append.mp h with hx | hx
    · exact bounded x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact bounded_zero
      · exact bounded_allM
  have held : ∀ x ∈ inp ++ [0,allM], holds inp.toFinset x := by
    intro x h; rcases List.mem_append.mp h with h | h
    · exact .inr (.inr (List.mem_toFinset.mpr h))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      exact h.imp_right Or.inl
  obtain ⟨L,hlen,zero,run⟩ := compile_all (by decide) false gs i _ _ hop boundRaw held hi
  obtain ⟨ws,t,hsub,hcard,ht,hcut,hit⟩ := extractCut G safe k inp nd bounded L run (by omega)
  have nt := zero rfl
  have ht0 : t = 0 := by omega
  subst t
  change cutFull false ws = true at hcut
  have no := checks ws (List.mem_sublists.mpr hsub) (by simpa using And.intro hcard hcut)
  simp only [Nat.sub_zero] at hit
  rw [no] at hit; contradiction
theorem cutRootSplit (G : Guard) (k e : ℕ) (ws : List ℕ) (hg : isGoal ws = false)
    (hbin : anyK (cutNode G k 0) (kidsBinRoot false e ws) = false) : cutRoot G k 0 e ws = false := by
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  have hb0 : Nat.ble 1 0 = false := rfl
  rw [hb0]; exact hbin
theorem cutNodeSplit (G : Guard) (k e : Nat) (ws : List Nat) (hg : isGoal ws = false)
    (h : anyK (cutNode G k 0) (kidsBin false e ws) = false) : cutNode G (k+1) 0 e ws = false := by
  simp only [cutNode]
  split <;> try rfl
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  exact h
end SixMonotone
namespace CertPieces
open BaseCircuit Dec01OrderedSplit SixMonotone
structure Branch where
  step : Nat → List Nat → Bool
  kids : List (Nat × List Nat)
abbrev Piece (b : Branch) (i n : Nat) := anyK b.step ((b.kids.drop i).take n) = false
abbrev Tail (b : Branch) (i : Nat) := anyK b.step (b.kids.drop i) = false
theorem add (b : Branch) (i n : Nat) (p : Piece b i n) (t : Tail b (i+n)) : Tail b i :=
  chainK b.step b.kids i n (i+n) rfl p t
theorem select (b : Branch) (i e : Nat) (ws : List Nat)
    (eq : (b.kids.drop i).head? = some (e,ws)) (p : b.step e ws = false) : Piece b i 1 :=
  blockOne eq p
theorem viewStep (f g : Nat → List Nat → Bool) (same : f = g) (e : Nat) (ws : List Nat)
    (p : f e ws = false) : g e ws = false := by
  subst g
  exact p
theorem addAt (b : Branch) (i n j : Nat) (same : i+n=j) (p : Piece b i n) (t : Tail b j) : Tail b i :=
  chainK b.step b.kids i n j same p t
theorem fromRoot (g : Guard) (k e : Nat) (ws : List Nat) (b : Branch)
    (same : b = ⟨cutNode g k 0,kidsBinRoot false e ws⟩) (goal : isGoal ws = false) (done : Tail b 0) :
    cutRoot g k 0 e ws = false := by
  subst b
  exact cutRootSplit g k e ws goal done
theorem fromNode (g : Guard) (k cap e : Nat) (ws : List Nat) (b : Branch) (budget : k+1=cap)
    (same : b = ⟨cutNode g k 0,kidsBin false e ws⟩) (goal : isGoal ws = false) (done : Tail b 0) :
    cutNode g cap 0 e ws = false := by
  subst b
  subst cap
  exact cutNodeSplit g k e ws goal done
def Pieces (b : Branch) : Nat → List (Nat × Nat) → Prop
  | i,[] => Tail b i
  | i,(n,j)::xs => i+n=j ∧ Piece b i n ∧ Pieces b j xs
theorem stitch (b : Branch) (i : Nat) (xs : List (Nat × Nat)) (h : Pieces b i xs) : Tail b i := by
  induction xs generalizing i with
  | nil => exact h
  | cons a as ih =>
    obtain ⟨n,j⟩ := a
    exact addAt b i n j h.1 h.2.1 (ih j h.2.2)
theorem signedRoot (k e : Nat) (ws : List Nat) (b : Branch) (same : b = ⟨Dec01Guarded.guarded_node k 0,kidsBinRoot false e ws⟩)
    (goal : isGoal ws = false) (done : Tail b 0) : Dec01Guarded.guarded_root k 0 e ws = false := by
  subst b
  change Bool.rec _ true (isGoal ws) = false
  rw [goal]
  dsimp only
  have z : Nat.ble 1 0 = false := rfl
  rw [z]
  exact done
theorem signedNode (k cap e : Nat) (ws : List Nat) (b : Branch) (budget : k+1=cap)
    (same : b = ⟨Dec01Guarded.guarded_node k 0,kidsBin false e ws⟩) (goal : isGoal ws = false) (done : Tail b 0) : Dec01Guarded.guarded_node cap 0 e ws = false := by
  subst b
  subst cap
  simp only [Dec01Guarded.guarded_node]
  split <;> try rfl
  change Bool.rec _ true (isGoal ws) = false
  rw [goal]
  dsimp only
  exact done
end CertPieces
namespace SixFine
open SixMonotone ColourReflection BaseCircuit
def samples : List Nat := [2,2,4,4,16,28,17,17,20,30,23,30,26,29,28,30,29,4,30,30,32,30,32,23,28,2,4,17,17,20,26,29,23,28,26,23,2,32,23,28,28,32,26,20,32,29,26,17,4,28,17,17,16,20,32,23,26,16,29,28,28,29,30,23,30,17,16,16,17,26,32,32,29,32,32,20,2,4,16,28,29,23,30,29,23,23,2,2,20,16,32,2,30,23,2,20,23,28,26,4,4,30,26,4,29,16,26,26,4,29,30,16,26,26,26,16,23,28,28,20,23,2,28,29,20,32,32,23,29,17,2,30,29,30,30,32,30,2,20,26,28,32,32,26,30,29,26,29,28,30] ++ [36,44,12,46,38,18,34,47,39,12,24,18,40,38,0,40,22,14,41,42,12,22,0,5,14,48,34,12,22,34,36,12,44,47,41,42,5,18,38,35,39,24,18,5,22,14,47,5,18,41,18,24,18,0,35,14,12,5,46,24,5,44,46,12,35,14,35,22,0,46,38,46,42,47,34,12,22,0,34,22,18,22,36,5,18,41,0,18,14,14,40,12,5,40,34,18,0,34,39,5,22,24,35,24,34,12,38,42,35,0,39,24,5,22,34,0,34,36,12,22,46,24,44,24,35,42,14,35,41,35,35,34,35,47,14,39,44,14,24,14,38,36,5,24,0,36,0,39,42,38]
def x0 : Nat := (0x1d800000a48 <<< 256) ||| (0x244130804048822 <<< 192) ||| (0x410301000400204 <<< 128) ||| (0x200109848c03000 <<< 64) ||| 0x100100602000f
def x1 : Nat := (0x80690101001 <<< 256) ||| (0x8002c00210a06008 <<< 192) ||| (0x1022448885000002 <<< 128) ||| (0x882000200401e <<< 64) ||| 0x21c8000180000d0
def x2 : Nat := (0x20020002090 <<< 256) ||| (0x52024e402000545 <<< 192) ||| (0x4804084248000400 <<< 128) ||| (0x91900001a1320800 <<< 64) ||| 0x80a0084920800500
def x3 : Nat := (0x2100028020 <<< 256) ||| (0x2809000000020200 <<< 192) ||| (0x80000025001e9811 <<< 128) ||| (0xc672d4600098120 <<< 64) ||| 0x3d026586c1017020
def x4 : Nat := (0x7e40504 <<< 256) ||| (0x5090081101401080 <<< 192) ||| (0x21090100102161e8 <<< 128) ||| (0x60004020140406c1 <<< 64) ||| 0x40401220007c8a00
def x5 : Nat := (0x561000a922a <<< 256) ||| (0xa862344a44224f41 <<< 192) ||| (0x8a22161389210168 <<< 128) ||| (0x402010040001 <<< 64) ||| 0x40000000002c8a00
def x6 : Nat := (0x2d0110000 <<< 256) ||| (0xc00000882008 <<< 192) ||| (0x4040800084ee84 <<< 128) ||| (0x72870c44cdc01ee0 <<< 64) ||| 0x1605e3462501103
def x7 : Nat := (0x2006580 <<< 256) ||| (0x449000b52a110004 <<< 192) ||| (0xd084012101000 <<< 128) ||| (0x468929a0200e00c <<< 64) ||| 0x1a1301820502403c
def x8 : Nat := (0x100da40044 <<< 256) ||| (0x1204020081449032 <<< 192) ||| (0x24802000200a0013 <<< 128) ||| (0x89102101203b0112 <<< 64) ||| 0xa48ca049988124c0
def inputs : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7,x8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 13) && cutFull false ws) = true → ws = inputs := by decide +kernel
end SixFine
namespace SixMonotone
open ColourReflection PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents Six124299Extended SixForcedCut
theorem transferM (xs roots : List Nat) (T d k : Nat) (evidence : List Evidence)
    (maskT : T &&& mask256 = T) (dom : d &&& mask256 = d)
    (nct : ¬ IsConst mask256 T) (ncs : ¬ IsConst d T)
    (legal : ∀ e ∈ evidence, valid (xs.map (· &&& mask256)) T d e)
    (distinct : (evidence.map Prod.fst).Nodup)
    (available : ∀ w ∈ xs.map (· &&& mask256), Avail d roots w)
    (low : MLower d roots T k) : MLower mask256 xs T (k+evidence.length) := by
  intro p bank hr hout
  obtain ⟨s,ws,hsp,nd,sub,run⟩ := extractM (Nat.and_self _) nct hr hout
  rw [maskT] at run
  have inc : (evidence.map Prod.fst).toFinset ⊆ (ws.filter (isConstB d)).toFinset := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have ev := legal e he
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨necessary ev run.asRun sub, ev.2.2.2.2⟩)
  have cardinal := Finset.card_le_card inc
  rw [List.toFinset_card_of_nodup distinct, List.toFinset_card_of_nodup (nd.filter _),
      List.length_map, ← List.countP_eq_length_filter] at cardinal
  obtain ⟨q,bank',hq,answer,used⟩ := contractM dom dom ncs run (roots := roots)
    (p := 0) (bank := roots) rfl (fun v hv => available v (sub v hv))
  have bound := low q bank' hq answer
  omega
theorem monoLowerSize (lb : Nat) (hlow : MLower mask256 xs T lb)
    (C : Circuit) (hm : Monotone2 C) (rep : Represents boardFn C) : lb ≤ C.size := by
  have hfan := allowed C hm
  have hsup0 : ∀ v ∈ xs, Avail mask256 xs v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := executeM C.gates xs hm 0 xs xs rfl hsup0
  have hout : (execN C.gates xs).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      have hgd : ((execN C.gates xs).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans (answer C hm rep ⟨r,hlt⟩)
    · simp [hlt]
  have hav : Avail mask256 bank ((execN C.gates xs).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav)
  change lb ≤ C.gates.length
  omega
end SixMonotone
namespace Six124299Upper15
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def witness : Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [7, 18]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [0, 21]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [22, 25]⟩], 26⟩
theorem upper : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 15 ∧ Represents (fun (i j : Fin 6) => Nat.testBit 8400896020 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, by decide +kernel, by decide, ?_⟩
  · intro gate hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
end Six124299Upper15
namespace SixFine
open SixMonotone Six124299Extended ColourReflection BaseCircuit PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Represents
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerIf (G : Guard) (safe : Safe G) (checked : cutRoot G 11 0 4 inputs = false) :
    MLower SixCertB.domain SixCertB.roots T 13 := by
  apply monoCutLower G safe (rs := samples) (inp := inputs) (k := 11)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · intro ws hw legal
    have h := classified ws hw legal
    subst ws
    exact checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liftMono (restricted : MLower SixCertB.domain SixCertB.roots T 13) : MLower mask256 xs T 15 := by
  apply transferM xs SixCertB.roots T SixCertB.domain 13 SixLower15.forced
  · decide +kernel
  · decide +kernel
  · unfold IsConst; decide +kernel
  · unfold IsConst; decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have all : (xs.map (· &&& mask256)).all (availB SixCertB.domain SixCertB.roots) = true := by decide +kernel
    exact (availB_iff _ _ _).mp (List.all_eq_true.mp all x hx)
  · exact restricted
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem answerIf (G : Guard) (safe : Safe G) (checked : cutRoot G 11 0 4 inputs = false) : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8400896020 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8400896020 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨Six124299Upper15.upper, ?_⟩
  intro circ hm _ rep
  exact monoLowerSize 15 (liftMono (lowerIf G safe checked)) circ hm rep
end SixFine
namespace SixPrice
open ColourReflection SixMonotone BaseCircuit
def builds (d : Nat) (roots : List Nat) (v k : Nat) : Prop :=
  ∀ p bank, MReach d roots p bank →
    ∃ q bs, q ≤ p+k ∧ MReach d roots q bs ∧ (∀ u, Avail d bank u → Avail d bs u) ∧ Avail d bs v
theorem rootAvailable {d : Nat} {roots : List Nat} {p bank} (h : MReach d roots p bank)
    {v : Nat} (hv : Avail d roots v) : Avail d bank v := by
  induction p generalizing bank with
  | zero => subst bank; exact hv
  | succ p ih =>
    rcases h with h | ⟨b,a,c,op,rfl,hr,_,_⟩
    · contradiction
    · exact avail_cons _ _ (ih hr)
theorem free {d r x} (h : Avail d r x) : builds d r x 0 := by
  intro p b hr
  exact ⟨p,b,by omega,hr,fun _ old => old,rootAvailable hr h⟩
theorem gate {d r a b h k} (op : Bool) (ha : builds d r a h) (hb : builds d r b k) :
    builds d r (binD d op a b) (h+k+1) := by
  intro p start hs
  obtain ⟨pa,ba,hpa,hra,oldA,avA⟩ := ha p start hs
  obtain ⟨pb,bb,hpb,hrb,oldB,avB⟩ := hb pa ba hra
  refine ⟨pb+1,binD d op a b::bb,by omega,.inr ⟨bb,a,b,op,rfl,hrb,oldB a avA,avB⟩,?_,?_,⟩
  · exact fun u hu => avail_cons _ _ (oldB u (oldA u hu))
  · exact .inr ⟨_,List.mem_cons_self,rfl⟩
def combine (d : Nat) (xs ys : List Nat) : List Nat :=
  xs.flatMap fun x => ys.flatMap fun y => [andD d x y, orD d x y]
theorem combineBuild {d stock xs ys h k}
    (hx : ∀ x ∈ xs, builds d stock x h) (hy : ∀ y ∈ ys, builds d stock y k)
    (z : Nat) (hz : z ∈ combine d xs ys) : builds d stock z (h+k+1) := by
  obtain ⟨x,hxm,rest⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hym,eq⟩ := List.mem_flatMap.mp rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
  rcases eq with rfl | rfl
  · exact gate false (hx x hxm) (hy y hym)
  · exact gate true (hx x hxm) (hy y hym)
structure Rule where
  domain : Nat
  roots : List Nat
  floor : Nat
  once : List Nat
  twice : List Nat
def Rule.Valid (r : Rule) : Prop :=
  r.domain &&& mask256 = r.domain ∧ r.domain &&& allM = r.domain ∧ ¬ IsConst r.domain fullM ∧
  MLower r.domain r.roots fullM r.floor ∧
  (∀ x ∈ r.once, x ∈ combine r.domain r.roots r.roots) ∧
  (∀ x ∈ r.twice, x ∈ combine r.domain r.once r.roots)
def Rule.cost (r : Rule) (w : Nat) : Option Nat :=
  let v := w &&& r.domain
  if availB r.domain r.roots w then some 0
  else if r.once.contains v then some 1
  else if r.twice.contains v then some 2 else none
theorem unmask {d roots w k} (h : builds d roots (w &&& d) k) : builds d roots w k := by
  intro p b hr
  obtain ⟨q,c,hq,hc,old,here⟩ := h p b hr
  exact ⟨q,c,hq,hc,old,avail_of_eq (mask_idemp d w) here⟩
theorem costBuild (r : Rule) (ok : r.Valid) (w k : Nat) (h : r.cost w = some k) :
    builds r.domain r.roots w k := by
  have root : ∀ x ∈ r.roots, builds r.domain r.roots x 0 :=
    fun x hx => free (.inr ⟨x,hx,rfl⟩)
  have one : ∀ x ∈ r.once, builds r.domain r.roots x 1 :=
    fun x hx => combineBuild root root x (ok.2.2.2.2.1 x hx)
  change (if availB r.domain r.roots w then some 0
    else if r.once.contains (w &&& r.domain) then some 1
    else if r.twice.contains (w &&& r.domain) then some 2 else none) = some k at h
  split at h
  · rename_i hh; cases h; exact free ((availB_iff _ _ _).mp hh)
  · split at h
    · rename_i hh; cases h
      exact unmask (one _ (by simpa using hh))
    · split at h
      · rename_i hh; cases h
        exact unmask (combineBuild one root _ (ok.2.2.2.2.2 _ (by simpa using hh)))
      · cases h
def Rule.total (r : Rule) : List Nat → Option Nat
  | [] => some 0
  | w :: ws => do
    let c ← r.cost w
    let b ← r.total ws
    return c+b
theorem totalBuild (r : Rule) (ok : r.Valid) (ws : List Nat) (work : Nat) (h : r.total ws = some work)
    (p : Nat) (bank : List Nat) (hs : MReach r.domain r.roots p bank) :
    ∃ q bs, q ≤ p+work ∧ MReach r.domain r.roots q bs ∧
      (∀ x, Avail r.domain bank x → Avail r.domain bs x) ∧ ∀ x ∈ ws, Avail r.domain bs x := by
  induction ws generalizing work p bank with
  | nil =>
    simp [Rule.total] at h
    exact ⟨p,bank,by omega,hs,fun _ hv => hv,by simp⟩
  | cons w ws ih =>
    cases hc : r.cost w with
    | none => simp [Rule.total,hc] at h
    | some c =>
      cases ht : r.total ws with
      | none => simp [Rule.total,hc,ht] at h
      | some t =>
        simp [Rule.total,hc,ht] at h
        obtain ⟨pa,ba,ha,hra,oldA,memA⟩ := costBuild r ok w c hc p bank hs
        obtain ⟨pb,bb,hb,hrb,oldB,memB⟩ := ih t ht pa ba hra
        refine ⟨pb,bb,by omega,hrb,fun v hv => oldB v (oldA v hv),?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact oldB _ memA
        · exact memB _ hv
def Rule.hit (r : Rule) (cap : Nat) (ws : List Nat) : Bool :=
  match r.total ws with
  | none => false
  | some k => decide (cap+k < r.floor + ws.countP (isConstB r.domain))
theorem ruleSafe (r : Rule) (ok : r.Valid) : Safe r.hit := by
  intro s cap ws hsc run
  cases ht : r.total ws with
  | none => simp [Rule.hit,ht]
  | some k =>
    obtain ⟨p,bank,hp,hr,_,av⟩ := totalBuild r ok ws k ht 0 r.roots rfl
    obtain ⟨q,new,hq,ho,used⟩ := contractM ok.1 ok.2.1 ok.2.2.1 run hr av
    have bound := ok.2.2.2.1 q new hq ho
    simp only [Rule.hit,ht,decide_eq_false_iff_not]
    omega
def checkRules (rules : List Rule) (cap : Nat) (ws : List Nat) : Bool :=
  rules.any fun r => r.hit cap ws
theorem checkRulesSafe (rules : List Rule) (ok : ∀ r ∈ rules, r.Valid) : Safe (checkRules rules) := by
  intro s cap ws hsc run
  apply List.any_eq_false.mpr
  intro r hr
  simpa using ruleSafe r (ok r hr) hsc run
theorem standardValid (r : Rule) (d : Nat) (xs : List Nat) (k : Nat)
    (same : r = ⟨d,xs,k,(combine d xs xs).eraseDups,(combine d (combine d xs xs).eraseDups xs).eraseDups⟩)
    (hd : d &&& mask256=d) (ha : d &&& allM=d) (hn : ¬ IsConst d fullM) (low : MLower d xs fullM k) : r.Valid := by
  subst r
  exact ⟨hd,ha,hn,low,fun _ h => List.mem_eraseDups.mp h,fun _ h => List.mem_eraseDups.mp h⟩
end SixPrice
namespace SixReceipt
open ColourReflection SixPrice SixMonotone
def root (r : Rule) (i : Nat) : Nat := r.roots[i]?.getD 0
theorem rootBuild (r : Rule) (i : Nat) : builds r.domain r.roots (root r i) 0 := by
  apply free
  unfold root
  cases h : r.roots[i]? with
  | none => exact .inl (.inl (by simp))
  | some x => exact .inr ⟨x,List.mem_of_getElem? h,rfl⟩
def first (r : Rule) (c : Nat) : Nat := root r ((c >>> 3) &&& 15)
def mid (r : Rule) (c : Nat) : Nat := root r ((c >>> 7) &&& 15)
def last (r : Rule) (c : Nat) : Nat := root r ((c >>> 11) &&& 15)
def expr (r : Rule) (c : Nat) : Nat × Nat :=
  let x := first r c
  let t := c &&& 7
  if t=0 then (x,0) else if t≤2 then
    (binD r.domain (t==2) x (mid r c),1)
  else (binD r.domain (t.testBit 0) (binD r.domain (t.testBit 1) x (mid r c)) (last r c),2)
theorem exprBuild (r : Rule) (c : Nat) : builds r.domain r.roots (expr r c).1 (expr r c).2 := by
  simp only [expr]
  split
  · exact rootBuild _ _
  · split
    · exact gate _ (rootBuild _ _) (rootBuild _ _)
    · exact gate _ (gate _ (rootBuild _ _) (rootBuild _ _)) (rootBuild _ _)
def price (r : Rule) (hint : Nat → Nat) (w : Nat) : Option Nat :=
  let v := w &&& r.domain
  if v==0 || v==r.domain then some 0 else
    let x := expr r (hint v)
    if (x.1 &&& r.domain)==v then some x.2 else none
theorem priceBuild (r : Rule) (hint : Nat → Nat) (w k : Nat) (h : price r hint w = some k) :
    builds r.domain r.roots w k := by
  simp only [price] at h
  split at h
  · rename_i hc
    cases h
    apply free
    apply Or.inl
    simp only [Bool.or_eq_true] at hc
    rcases hc with hz | hd
    · exact Or.inl (eq_of_beq hz)
    · exact Or.inr (eq_of_beq hd)
  · split at h
    · rename_i he
      cases h
      intro p bank hr
      obtain ⟨q,b,hq,hb,old,av⟩ := exprBuild r (hint (w &&& r.domain)) p bank hr
      exact ⟨q,b,hq,hb,old,avail_of_eq (eq_of_beq he) av⟩
    · contradiction
def total (r : Rule) (hint : Nat → Nat) : List Nat → Option Nat
  | [] => some 0
  | w::ws => do
    let a ← price r hint w
    let b ← total r hint ws
    return a+b
theorem totalCert (r : Rule) (hint : Nat → Nat) (ws : List Nat) (k : Nat) (h : total r hint ws = some k)
    (p : Nat) (bank : List Nat) (hs : MReach r.domain r.roots p bank) :
    ∃ q bs, q ≤ p+k ∧ MReach r.domain r.roots q bs ∧
      (∀ x, Avail r.domain bank x → Avail r.domain bs x) ∧ ∀ x ∈ ws, Avail r.domain bs x := by
  induction ws generalizing k p bank with
  | nil =>
    simp [total] at h
    exact ⟨p,bank,by omega,hs,fun _ hv => hv,by simp⟩
  | cons w ws ih =>
    cases hc : price r hint w with
    | none => simp [total,hc] at h
    | some c =>
      cases ht : total r hint ws with
      | none => simp [total,hc,ht] at h
      | some t =>
        simp [total,hc,ht] at h
        obtain ⟨pa,ba,ha,hra,oldA,memA⟩ := priceBuild r hint w c hc p bank hs
        obtain ⟨pb,bb,hb,hrb,oldB,memB⟩ := ih t ht pa ba hra
        refine ⟨pb,bb,by omega,hrb,fun v hv => oldB v (oldA v hv),?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact oldB _ memA
        · exact memB _ hv
def hit (r : Rule) (hint : Nat → Nat) (cap : Nat) (ws : List Nat) : Bool :=
  match total r hint ws with
  | none => false
  | some k => decide (cap+k < r.floor + ws.countP (isConstB r.domain))
theorem safe (r : Rule) (ok : r.Valid) (hint : Nat → Nat) : Safe (hit r hint) := by
  intro s cap ws le run
  cases ht : total r hint ws with
  | none => simp [hit,ht]
  | some k =>
    obtain ⟨p,bank,hp,hr,_,av⟩ := totalCert r hint ws k ht 0 r.roots rfl
    obtain ⟨q,b,hq,ho,used⟩ := contractM ok.1 ok.2.1 ok.2.2.1 run hr av
    have bound := ok.2.2.2.1 q b hq ho
    simp only [hit,ht,decide_eq_false_iff_not]
    omega
end SixReceipt
namespace SixWeight
open SixMonotone ColourReflection BaseCircuit
theorem wireCount {d y s ws} (run : MRun d y s ws) : ws.length ≤ s+1 := by
  induction run with
  | done => simp
  | perm hp _ ih => rwa [←hp.length_eq]
  | @two s a b r op ka kb _ _ _ _ ih =>
    cases ka <;> cases kb <;> simp [kept] at ih ⊢ <;> omega
theorem formulaBound {d y s ws} (fee : Nat → Nat)
    (sub : ∀ (op : Bool) (a b : Nat), fee (if op then andD d a b else orD d a b) ≤ fee a + fee b)
    (run : MRun d y s ws) (tight : s+1 ≤ ws.length) : fee y ≤ (ws.map fee).sum := by
  induction run with
  | done => simp
  | perm hp _ ih =>
    rw [←(hp.map fee).sum_eq]
    exact ih (by rwa [hp.length_eq])
  | @two s a b r op ka kb _ _ _ next ih =>
    have card := wireCount next
    have flags : ka = false ∧ kb = false := by
      cases ka <;> cases kb <;> simp [kept] at card tight ⊢ <;> omega
    obtain ⟨rfl,rfl⟩ := flags
    have recursive := ih (by simp [kept] at tight ⊢; omega)
    have step := sub op a b
    simp [kept] at recursive ⊢
    omega
def weights : Nat := (0xa5504444a954 <<< 64) ||| 0x4444a5948888e998
def weight (x : Nat) := (weights >>> (2*x)) &&& 3
def code (rs : List Nat) (w : Nat) := projBit rs w &&& 63
theorem short (rs : List Nat) (w : Nat) : code rs w < 64 :=
  lt_of_le_of_lt Nat.and_le_right (by decide)
theorem testTable : ∀ a b : Fin 64,
    weight (a.val &&& b.val) ≤ weight a.val + weight b.val ∧
    weight (a.val ||| b.val) ≤ weight a.val + weight b.val := by decide +kernel
theorem combine {rs : List Nat} (legal : ∀ i ∈ rs, allM.testBit i = true) (op : Bool) (a b : Nat) :
    weight (code rs (if op then andD allM a b else orD allM a b)) ≤ weight (code rs a) + weight (code rs b) := by
  have h := testTable ⟨_,short rs a⟩ ⟨_,short rs b⟩
  cases op
  · simp only [Bool.false_eq_true,ite_false]
    have both : code rs (orD allM a b) = code rs a ||| code rs b := by
      simp only [code,projBit_orD legal]
      exact Nat.and_or_distrib_right _ _ _
    rw [both]; exact h.2
  · simp only [ite_true]
    have both : code rs (andD allM a b) = code rs a &&& code rs b := by
      simp only [code,projBit_andD legal]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and]
      cases (63 : Nat).testBit i <;> cases (projBit rs a).testBit i <;> cases (projBit rs b).testBit i <;> rfl
    rw [both]; exact h.1
def test (rs : List Nat) (cap : Nat) (ws : List Nat) :=
  (ws.length == cap+1) && decide ((ws.map (fun w => weight (code rs w))).sum < weight (code rs fullM))
theorem testSafe (rs : List Nat) (legal : ∀ i ∈ rs, allM.testBit i = true) : Safe (test rs) := by
  intro s cap ws le run
  by_cases he : ws.length = cap+1
  · have h := formulaBound (fun w => weight (code rs w)) (combine legal) run (by omega)
    simp [test,he,Nat.not_lt_of_ge h]
  · simp [test,he]
end SixWeight
namespace SixGrade
open SixMonotone BaseCircuit
def firstBit (v : Nat) := (v ^^^ (v &&& (v-1))).log2
def pick (grade : Nat → Nat) : List Nat → Nat → Nat → Nat → Nat
  | [],_,_,c => if c = 0 then 16 else firstBit c
  | w::ws,a,b,c =>
    let v := grade w
    let z := v &&& 65535
    let one := (v >>> 16) &&& 65535
    let c' := (c &&& z) ||| (b &&& one) ||| (a &&& (v >>> 32))
    if c'=0 then 16 else pick grade ws (a &&& z) ((b &&& z) ||| (a &&& one)) c'
def ranked (grade : Nat → Nat) (positions : Nat → List Nat) (cap : Nat) (ws : List Nat) : Bool :=
  if cap+1=ws.length then
    let i := pick grade ws 65535 65535 65535
    if i<16 then SixWeight.test (positions i) cap ws else false
  else false
theorem rankedSafe (grade : Nat → Nat) (positions : Nat → List Nat)
    (legal : ∀ i : Fin 16, (positions i.val).all allM.testBit = true) : Safe (ranked grade positions) := by
  intro s cap ws small run
  simp only [ranked]
  split
  · split
    · rename_i hi
      apply SixWeight.testSafe _ _ small run
      intro x hx
      exact List.all_eq_true.mp (legal ⟨_,hi⟩) x hx
    · rfl
  · rfl
def mix (v : Nat) : Nat :=
  let x := ((v ^^^ (v >>> 16)) * 2246822519) &&& 4294967295
  ((x ^^^ (x >>> 13)) * 3266489917) &&& 4294967295
def slot (g h n : Nat) := if g % 2=1 then g/2 else mix (h ^^^ (g/2))%n
def parallelFees (v0 v1 v2 v3 v4 v5 : Nat) : Nat :=
  let n0 := v0 ^^^ 65535
  let n1 := v1 ^^^ 65535
  let n2 := v2 ^^^ 65535
  let n3 := v3 ^^^ 65535
  let n4 := v4 ^^^ 65535
  let n5 := v5 ^^^ 65535
  let t0 := n0 ||| v4
  let t1 := (v5 &&& t0) ||| (n5 &&& n0)
  let t2 := n1 &&& t1
  let t3 := n2 &&& t2
  let t4 := (v3 &&& t1) ||| (n3 &&& t3)
  let t5 := v0 &&& v4
  let t6 := v0 &&& n4
  let t7 := (v5 &&& t6) ||| (n5 &&& t5)
  let t8 := v5 ||| n0
  let t9 := (v1 &&& t8) ||| (n1 &&& t7)
  let t10 := n1 &&& t0
  let t11 := (v2 &&& t10) ||| (n2 &&& t9)
  let t12 := (v3 &&& t7) ||| (n3 &&& t11)
  let t13 := n5 &&& t6
  let t14 := n5 &&& v0
  let t15 := (v1 &&& t14) ||| (n1 &&& t13)
  let t16 := v5 ||| t0
  let t17 := (v1 &&& t16) ||| (n1 &&& t6)
  let t18 := (v2 &&& t17) ||| (n2 &&& t15)
  let t19 := (v3 &&& t13) ||| (n3 &&& t18)
  t4 ||| (t12 <<< 16) ||| (t19 <<< 32)
end SixGrade
namespace SixRule0
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200ce10466c00000 <<< 128) ||| 0x115555
def rs : List Nat := [(0x2000200020000000 <<< 128) ||| 0x10440, (0x400004000000 <<< 128) ||| 0x50, (0x4000040000000 <<< 128) ||| 0x500, (0x400000000 <<< 128) ||| 0x15000, (0x2008010000000000 <<< 128) ||| 0x100000, (0x200000400000 <<< 128) ||| 0x5, (0xc000002000000 <<< 128) ||| 0x4014, (0x400000800000 <<< 128) ||| 0x101101, (0xc400002800000 <<< 128) ||| 0x105115]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,11,one,two⟩
def samples : List Nat := (List.replicate 2 [6,6,6,6,6,6,10,10,10,10,10,10,16,16,16,16,16,16,4,4,4,4,4,4,14,14,14,14,14,14,2,2,2,2,2,2,8,8,8,8,8,8,12,12,12,12,12,12,20,20,20,20,20,20,0,0,0,0,0,0]).flatten ++ [6,6,6,6,6,6,10,10,10,10,10,10,16,16,16,16,16,16,4,4,4,4,4,4,14,14,14,14,14,14] ++ (List.replicate 25 [162,189,173,178,179,174]).flatten
end SixRule0
namespace SixRule1
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x28510004400000 <<< 128) ||| 0x140015
def rs : List Nat := [(0x20100000000000 <<< 128) ||| 0x40000, (0x20400004000000 <<< 128) ||| 0x10, (0x8010000000000 <<< 128) ||| 0x140000, (0x8000000000000 <<< 128) ||| 0x14, (0x400000000000 <<< 128) ||| 0x100001, (0x100000400000 <<< 128) ||| 0x5]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [18,18,18,18,4,4,4,4,20,20,20,20,2,2,2,2,0,0,0,0]).flatten ++ [18,18,18,18,4,4,4,4,20,20] ++ (List.replicate 37 [181,179,174,172]).flatten ++ [181,179]
end SixRule1
namespace SixRule2
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x4e00466c00000 <<< 128) ||| 0x15555
def rs : List Nat := [(0x400004000000 <<< 128) ||| 0x50, (0x200020000000 <<< 128) ||| 0x10440, (0x400000000 <<< 128) ||| 0x15000, (0x4000002000000 <<< 128) ||| 0x4014, (0x4000040000000 <<< 128) ||| 0x500, (0x200000400000 <<< 128) ||| 0x5, (0x400000800000 <<< 128) ||| 0x1101, (0x600000c00000 <<< 128) ||| 0x1105]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,10,one,two⟩
def samples : List Nat := (List.replicate 4 [6,6,6,6,16,16,16,16,4,4,4,4,14,14,14,14,10,10,10,10,2,2,2,2,12,12,12,12,8,8,8,8,0,0,0,0]).flatten ++ [6,6,6,6,16,16] ++ (List.replicate 37 [162,178,173,174]).flatten ++ [162,178]
end SixRule2
namespace SixRule3
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200cc10066800000 <<< 128) ||| 0x100550
def rs : List Nat := [(0x2000000020000000 <<< 128) ||| 0x440, (0x400004000000 <<< 128) ||| 0x50, (0x4000040000000 <<< 128) ||| 0x500, (0x2008010000000000 <<< 128) ||| 0x100000, (0xc000002000000 <<< 128) ||| 0x10, (0x400000800000 <<< 128) ||| 0x100100, (0xc400002800000 <<< 128) ||| 0x100110]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [6,6,6,6,10,10,10,10,4,4,4,4,8,8,8,8,20,20,20,20]).flatten ++ [6,6,6,6,10,10,10,10,4,4] ++ (List.replicate 37 [189,178,179,174]).flatten ++ [189,178]
end SixRule3
namespace SixRule4
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0xc930042c00000 <<< 128) ||| 0x140105
def rs : List Nat := [(0x1 <<< 192) ||| (0x120000000000 <<< 128) ||| 0x40000, (0x8010000000000 <<< 128) ||| 0x140000, (0x100000400000 <<< 128) ||| 0x5, (0x1 <<< 192) ||| (0xc000042000000 <<< 128) ||| 0x104, (0x800000 <<< 128) ||| 0x100101]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [18,18,18,18,2,2,2,2,20,20,20,20,0,0,0,0,8,8,8,8]).flatten ++ [18,18,18,18,2,2,2,2,20,20] ++ (List.replicate 37 [172,192,179,151]).flatten ++ [172,192]
end SixRule4
namespace SixRule5
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200 <<< 192) ||| (0x28c30406800000 <<< 128) ||| 0x145010
def rs : List Nat := [(0x200 <<< 192) ||| (0x20020000000000 <<< 128) ||| 0x40000, (0x8010000000000 <<< 128) ||| 0x140000, (0x400000800000 <<< 128) ||| 0x101000, (0x20400004000000 <<< 128) ||| 0x10, (0x200 <<< 192) ||| (0x400000000 <<< 128) ||| 0x5000, (0x8000002000000 <<< 128) ||| 0x4010, (0x200 <<< 192) ||| (0x8000402000000 <<< 128) ||| 0x5010]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [18,18,18,18,20,20,20,20,12,12,12,12,4,4,4,4,14,14,14,14]).flatten ++ [18,18,18,18,20,20,20,20,12,12] ++ (List.replicate 37 [181,174,201,179]).flatten ++ [181,174]
end SixRule5
namespace SixRule6
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200ca10062c00000 <<< 128) ||| 0x100505
def rs : List Nat := [(0xc000002000000 <<< 128) ||| 0x4, (0x200000400000 <<< 128) ||| 0x5, (0x800000 <<< 128) ||| 0x100101, (0x4000040000000 <<< 128) ||| 0x500, (0x2008210020000000 <<< 128) ||| 0x100400, (0x2000200020000000 <<< 128) ||| 0x400]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [2,2,2,2,0,0,0,0,8,8,8,8,20,20,20,20,10,10,10,10]).flatten ++ [2,2,2,2,0,0,0,0,8,8] ++ (List.replicate 37 [151,178,179,173]).flatten ++ [151,178]
end SixRule6
namespace SixRule7
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0xc930042c00000 <<< 128) ||| 0x140105
def rs : List Nat := [(0x1 <<< 192) ||| (0x120000000000 <<< 128) ||| 0x40000, (0xc000002000000 <<< 128) ||| 0x4, (0x1 <<< 192) ||| (0x4000040000000 <<< 128) ||| 0x100, (0x8010000000000 <<< 128) ||| 0x140000, (0x100000400000 <<< 128) ||| 0x5, (0x800000 <<< 128) ||| 0x100101]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 6 [18,18,18,18,18,2,2,2,2,2,8,8,8,8,8,20,20,20,20,20,0,0,0,0,0]).flatten ++ (List.replicate 30 [192,178,179,172,151]).flatten
end SixRule7
namespace SixRule8
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0x2000b30060c00000 <<< 128) ||| 0x140501
def rs : List Nat := [(0x1 <<< 192) ||| (0x120000000000 <<< 128) ||| 0x40000, (0x2000010000000000 <<< 128) ||| 0x140000, (0x1 <<< 192) ||| (0x40000000 <<< 128) ||| 0x500, (0x2000300020400000 <<< 128) ||| 0x401, (0x800000 <<< 128) ||| 0x100101]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [18,18,18,18,10,10,10,10,20,20,20,20,8,8,8,8,0,0,0,0]).flatten ++ [18,18,18,18,10,10,10,10,20,20] ++ (List.replicate 37 [192,172,189,151]).flatten ++ [192,172]
end SixRule8
namespace SixRule9
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0x2000b30060c00000 <<< 128) ||| 0x140501
def rs : List Nat := [(0x2000200020000000 <<< 128) ||| 0x400, (0x1 <<< 192) ||| (0x40000000 <<< 128) ||| 0x500, (0x2000010000000000 <<< 128) ||| 0x140000, (0x800000 <<< 128) ||| 0x100101, (0x1 <<< 192) ||| (0x320000400000 <<< 128) ||| 0x40001, (0x300000400000 <<< 128) ||| 0x1]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [10,10,10,10,8,8,8,8,20,20,20,20,18,18,18,18,0,0,0,0]).flatten ++ [10,10,10,10,8,8,8,8,20,20] ++ (List.replicate 37 [189,151,192,173]).flatten ++ [189,151]
end SixRule9
namespace SixRule10
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200c810462800000 <<< 128) ||| 0x115500
def rs : List Nat := [(0x2000000020000000 <<< 128) ||| 0x10400, (0x4000040000000 <<< 128) ||| 0x500, (0x400000000 <<< 128) ||| 0x15000, (0x2008010000000000 <<< 128) ||| 0x100000, (0xc000002000000 <<< 128) ||| 0x4000, (0x800000 <<< 128) ||| 0x101100, (0xc000002800000 <<< 128) ||| 0x105100]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 5 [10,10,10,10,10,16,16,16,16,16,14,14,14,14,14,8,8,8,8,8,12,12,12,12,12,20,20,20,20,20]).flatten ++ (List.replicate 30 [162,189,178,179,151]).flatten
end SixRule10
namespace SixRule11
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0xe00426c00000 <<< 128) ||| 0x15055
def rs : List Nat := [(0x200000400000 <<< 128) ||| 0x5, (0x200020000000 <<< 128) ||| 0x10040, (0x2000000 <<< 128) ||| 0x4014, (0x400000000 <<< 128) ||| 0x15000, (0x400004800000 <<< 128) ||| 0x1051]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 5 [2,2,2,2,16,16,16,16,14,14,14,14,0,0,0,0,6,6,6,6,4,4,4,4,12,12,12,12]).flatten ++ [2,2,2,2,16,16,16,16,14,14] ++ (List.replicate 37 [173,153,162,151]).flatten ++ [173,153]
end SixRule11
namespace SixRule12
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x2008a10422c00000 <<< 128) ||| 0x115005
def rs : List Nat := [(0x8000002000000 <<< 128) ||| 0x4004, (0x200000400000 <<< 128) ||| 0x5, (0x400000000 <<< 128) ||| 0x15000, (0x2008010000000000 <<< 128) ||| 0x100000, (0x2000200020000000 <<< 128) ||| 0x10000, (0x800000 <<< 128) ||| 0x101001, (0x2000200020800000 <<< 128) ||| 0x111001]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 5 [2,2,2,2,2,14,14,14,14,14,16,16,16,16,16,0,0,0,0,0,12,12,12,12,12,20,20,20,20,20]).flatten ++ (List.replicate 30 [162,179,173,189,151]).flatten
end SixRule12
namespace SixRule13
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0xc930042c00000 <<< 128) ||| 0x140105
def rs : List Nat := [(0x1 <<< 192) ||| (0x120000000000 <<< 128) ||| 0x40000, (0x8010000000000 <<< 128) ||| 0x140000, (0x800000 <<< 128) ||| 0x100101, (0x100000400000 <<< 128) ||| 0x5, (0x1 <<< 192) ||| (0xc000042000000 <<< 128) ||| 0x104, (0xc000002000000 <<< 128) ||| 0x4]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [18,18,18,18,20,20,20,20,0,0,0,0,8,8,8,8,2,2,2,2]).flatten ++ [18,18,18,18,20,20,20,20,0,0] ++ (List.replicate 37 [151,172,192,179]).flatten ++ [151,172]
end SixRule13
namespace SixRule14
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x201 <<< 192) ||| (0xc830442800000 <<< 128) ||| 0x145100
def rs : List Nat := [(0x201 <<< 192) ||| (0x20000000000 <<< 128) ||| 0x40000, (0x8010000000000 <<< 128) ||| 0x140000, (0x200 <<< 192) ||| (0x400000000 <<< 128) ||| 0x5000, (0x800000 <<< 128) ||| 0x101100, (0x1 <<< 192) ||| (0xc000042000000 <<< 128) ||| 0x4100, (0x1 <<< 192) ||| (0x4000040000000 <<< 128) ||| 0x100]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [18,18,18,18,20,20,20,20,12,12,12,12,14,14,14,14,8,8,8,8]).flatten ++ [18,18,18,18,20,20,20,20,12,12] ++ (List.replicate 37 [201,151,179,192]).flatten ++ [201,151]
end SixRule14
namespace SixRule15
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x4e00466c00000 <<< 128) ||| 0x15555
def rs : List Nat := [(0x400004000000 <<< 128) ||| 0x50, (0x4000002000000 <<< 128) ||| 0x4014, (0x400000000 <<< 128) ||| 0x15000, (0x200020000000 <<< 128) ||| 0x10440, (0x200000400000 <<< 128) ||| 0x5, (0x4000040000000 <<< 128) ||| 0x500, (0x400000800000 <<< 128) ||| 0x1101, (0x4400040800000 <<< 128) ||| 0x1501]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,10,one,two⟩
def samples : List Nat := (List.replicate 4 [4,4,4,4,14,14,14,14,6,6,6,6,16,16,16,16,2,2,2,2,10,10,10,10,12,12,12,12,0,0,0,0,8,8,8,8]).flatten ++ [4,4,4,4,14,14] ++ (List.replicate 37 [162,173,178,174]).flatten ++ [162,173]
end SixRule15
namespace SixRule16
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200ce10466c00000 <<< 128) ||| 0x115555
def rs : List Nat := [(0x4000040000000 <<< 128) ||| 0x500, (0x400004000000 <<< 128) ||| 0x50, (0x200000400000 <<< 128) ||| 0x5, (0x400000000 <<< 128) ||| 0x15000, (0x2000200020000000 <<< 128) ||| 0x10440, (0x400000800000 <<< 128) ||| 0x101101, (0x200c010002000000 <<< 128) ||| 0x104014]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,11,one,two⟩
def samples : List Nat := (List.replicate 3 [10,10,10,10,10,6,6,6,6,6,16,16,16,16,16,8,8,8,8,8,0,0,0,0,0,12,12,12,12,12,4,4,4,4,4,2,2,2,2,2,14,14,14,14,14,20,20,20,20,20]).flatten ++ (List.replicate 30 [162,173,174,178,189]).flatten
end SixRule16
namespace SixRule17
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200ce10466c00000 <<< 128) ||| 0x115555
def rs : List Nat := [(0x2008010000000000 <<< 128) ||| 0x100000, (0x400000800000 <<< 128) ||| 0x101101, (0x200000400000 <<< 128) ||| 0x5, (0x4000040000000 <<< 128) ||| 0x500, (0x400000000 <<< 128) ||| 0x15000, (0x400004000000 <<< 128) ||| 0x50, (0xc000002000000 <<< 128) ||| 0x4014, (0x2000200020000000 <<< 128) ||| 0x10440, (0x200c200022000000 <<< 128) ||| 0x14454]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,11,one,two⟩
def samples : List Nat := (List.replicate 2 [20,20,20,20,20,20,0,0,0,0,0,0,8,8,8,8,8,8,12,12,12,12,12,12,2,2,2,2,2,2,14,14,14,14,14,14,4,4,4,4,4,4,10,10,10,10,10,10,16,16,16,16,16,16,6,6,6,6,6,6]).flatten ++ [20,20,20,20,20,20,0,0,0,0,0,0,8,8,8,8,8,8,12,12,12,12,12,12,2,2,2,2,2,2] ++ (List.replicate 25 [162,174,179,178,189,173]).flatten
end SixRule17
namespace SixRule18
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x4e00466c00000 <<< 128) ||| 0x15555
def rs : List Nat := [(0x4000040000000 <<< 128) ||| 0x500, (0x200020000000 <<< 128) ||| 0x10440, (0x400000000 <<< 128) ||| 0x15000, (0x400000800000 <<< 128) ||| 0x1101, (0x400004000000 <<< 128) ||| 0x50, (0x200000400000 <<< 128) ||| 0x5, (0x4000002000000 <<< 128) ||| 0x4014, (0x4200002400000 <<< 128) ||| 0x4015]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,10,one,two⟩
def samples : List Nat := (List.replicate 4 [10,10,10,10,16,16,16,16,8,8,8,8,12,12,12,12,6,6,6,6,0,0,0,0,14,14,14,14,4,4,4,4,2,2,2,2]).flatten ++ [10,10,10,10,16,16] ++ (List.replicate 37 [162,174,173,178]).flatten ++ [162,174]
end SixRule18
namespace SixRule19
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0x2020f30064c00000 <<< 128) ||| 0x140541
def rs : List Nat := [(0x20400004000000 <<< 128) ||| 0x40, (0x300000400000 <<< 128) ||| 0x1, (0x1 <<< 192) ||| (0x20120000000000 <<< 128) ||| 0x40000, (0x2000010000000000 <<< 128) ||| 0x140000, (0x1 <<< 192) ||| (0x40000000 <<< 128) ||| 0x500, (0x2000200020000000 <<< 128) ||| 0x440, (0x400000800000 <<< 128) ||| 0x100101]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,8,one,two⟩
def samples : List Nat := (List.replicate 4 [18,18,18,18,18,18,6,6,6,6,6,6,10,10,10,10,10,10,0,0,0,0,0,0,20,20,20,20,20,20,8,8,8,8,8,8]).flatten ++ [18,18,18,18,18,18] ++ (List.replicate 25 [181,172,192,173,189,174]).flatten
end SixRule19
namespace SixRule20
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200ce10466c00000 <<< 128) ||| 0x115555
def rs : List Nat := [(0xc000002000000 <<< 128) ||| 0x4014, (0x400004000000 <<< 128) ||| 0x50, (0x200000400000 <<< 128) ||| 0x5, (0x400000000 <<< 128) ||| 0x15000, (0x2008010000000000 <<< 128) ||| 0x100000, (0x4000040000000 <<< 128) ||| 0x500, (0x2000200020000000 <<< 128) ||| 0x10440, (0x400000800000 <<< 128) ||| 0x101101, (0x2000600020800000 <<< 128) ||| 0x111541]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,11,one,two⟩
def samples : List Nat := (List.replicate 2 [4,4,4,4,4,4,2,2,2,2,2,2,14,14,14,14,14,14,6,6,6,6,6,6,16,16,16,16,16,16,10,10,10,10,10,10,0,0,0,0,0,0,12,12,12,12,12,12,20,20,20,20,20,20,8,8,8,8,8,8]).flatten ++ [4,4,4,4,4,4,2,2,2,2,2,2,14,14,14,14,14,14,6,6,6,6,6,6,16,16,16,16,16,16] ++ (List.replicate 25 [162,179,178,173,189,174]).flatten
end SixRule20
namespace SixRule21
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x4c00466800000 <<< 128) ||| 0x15550
def rs : List Nat := [(0x4000040000000 <<< 128) ||| 0x500, (0x4000002000000 <<< 128) ||| 0x4010, (0x20000000 <<< 128) ||| 0x10440, (0x400000000 <<< 128) ||| 0x15000, (0x400004800000 <<< 128) ||| 0x1150]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 5 [10,10,10,10,14,14,14,14,16,16,16,16,8,8,8,8,4,4,4,4,6,6,6,6,12,12,12,12]).flatten ++ [10,10,10,10,14,14,14,14,16,16] ++ (List.replicate 37 [178,157,162,151]).flatten ++ [178,157]
end SixRule21
namespace SixRule22
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200ca10462c00000 <<< 128) ||| 0x115505
def rs : List Nat := [(0x2000200020000000 <<< 128) ||| 0x10400, (0x4000040000000 <<< 128) ||| 0x500, (0x800000 <<< 128) ||| 0x101101, (0x400000000 <<< 128) ||| 0x15000, (0x200000400000 <<< 128) ||| 0x5, (0x200c010002000000 <<< 128) ||| 0x104004, (0xc000002000000 <<< 128) ||| 0x4004]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,9,one,two⟩
def samples : List Nat := (List.replicate 3 [10,10,10,10,10,8,8,8,8,8,16,16,16,16,16,12,12,12,12,12,0,0,0,0,0,20,20,20,20,20,14,14,14,14,14,2,2,2,2,2]).flatten ++ [10,10,10,10,10,8,8,8,8,8,16,16,16,16,16,12,12,12,12,12,0,0,0,0,0,20,20,20,20,20] ++ (List.replicate 30 [151,162,173,189,178]).flatten
end SixRule22
namespace SixRule23
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x4e00466c00000 <<< 128) ||| 0x15555
def rs : List Nat := [(0x200000400000 <<< 128) ||| 0x5, (0x4000040000000 <<< 128) ||| 0x500, (0x400000000 <<< 128) ||| 0x15000, (0x4000002000000 <<< 128) ||| 0x4014, (0x200020000000 <<< 128) ||| 0x10440, (0x400004800000 <<< 128) ||| 0x1151]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,9,one,two⟩
def samples : List Nat := (List.replicate 4 [2,2,2,2,14,14,14,14,10,10,10,10,16,16,16,16,0,0,0,0,8,8,8,8,12,12,12,12,4,4,4,4,6,6,6,6]).flatten ++ [2,2,2,2,14,14] ++ (List.replicate 37 [162,178,173,151]).flatten ++ [162,178]
end SixRule23
namespace SixRule24
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x2008e10026c00000 <<< 128) ||| 0x100055
def rs : List Nat := [(0x8000002000000 <<< 128) ||| 0x14, (0x400004000000 <<< 128) ||| 0x50, (0x200000400000 <<< 128) ||| 0x5, (0x2008010000000000 <<< 128) ||| 0x100000, (0x2000200020000000 <<< 128) ||| 0x40, (0x400000800000 <<< 128) ||| 0x100001, (0x2000600020800000 <<< 128) ||| 0x100041]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [4,4,4,4,2,2,2,2,6,6,6,6,0,0,0,0,20,20,20,20]).flatten ++ [4,4,4,4,2,2,2,2,6,6] ++ (List.replicate 37 [179,173,189,174]).flatten ++ [179,173]
end SixRule24
namespace SixRule25
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0x202cf30066c00000 <<< 128) ||| 0x140555
def rs : List Nat := [(0x300000400000 <<< 128) ||| 0x5, (0xc000002000000 <<< 128) ||| 0x14, (0x1 <<< 192) ||| (0x4000040000000 <<< 128) ||| 0x500, (0x2000200020000000 <<< 128) ||| 0x440, (0x2008010000000000 <<< 128) ||| 0x140000, (0x400000800000 <<< 128) ||| 0x100101, (0x1 <<< 192) ||| (0x20520004000000 <<< 128) ||| 0x40050]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,10,one,two⟩
def samples : List Nat := (List.replicate 2 [2,2,2,2,2,2,2,10,10,10,10,10,10,10,0,0,0,0,0,0,0,8,8,8,8,8,8,8,20,20,20,20,20,20,20,4,4,4,4,4,4,4,6,6,6,6,6,6,6,18,18,18,18,18,18,18]).flatten ++ [2,2,2,2,2,2,2,10,10,10,10,10,10,10,0,0,0,0,0,0,0,8,8,8,8,8,8,8,20,20,20,20,20,20,20,4,4,4] ++ (List.replicate 21 [178,173,179,189,172,192,174]).flatten ++ [178,173,179]
end SixRule25
namespace SixRule26
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0x2020c30064800000 <<< 128) ||| 0x140540
def rs : List Nat := [(0x20400004000000 <<< 128) ||| 0x40, (0x1 <<< 192) ||| (0x20020000000000 <<< 128) ||| 0x40000, (0x2000000020000000 <<< 128) ||| 0x440, (0x2000010000000000 <<< 128) ||| 0x140000, (0x1 <<< 192) ||| (0x40000000 <<< 128) ||| 0x500, (0x400000800000 <<< 128) ||| 0x100100]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [6,6,6,6,18,18,18,18,10,10,10,10,20,20,20,20,8,8,8,8]).flatten ++ [6,6,6,6,18,18,18,18,10,10] ++ (List.replicate 37 [181,189,192,174]).flatten ++ [181,189]
end SixRule26
namespace SixRule27
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0x2000b30060c00000 <<< 128) ||| 0x140501
def rs : List Nat := [(0x1 <<< 192) ||| (0x120000000000 <<< 128) ||| 0x40000, (0x2000200020000000 <<< 128) ||| 0x400, (0x300000400000 <<< 128) ||| 0x1, (0x2000010000000000 <<< 128) ||| 0x140000, (0x1 <<< 192) ||| (0x40000000 <<< 128) ||| 0x500, (0x800000 <<< 128) ||| 0x100101]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 6 [18,18,18,18,18,10,10,10,10,10,0,0,0,0,0,20,20,20,20,20,8,8,8,8,8]).flatten ++ (List.replicate 30 [172,173,189,192,151]).flatten
end SixRule27
namespace SixRule28
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x201 <<< 192) ||| (0x200cb30462c00000 <<< 128) ||| 0x155505
def rs : List Nat := [(0x201 <<< 192) ||| (0x120000000000 <<< 128) ||| 0x40000, (0x2000200020000000 <<< 128) ||| 0x10400, (0x800000 <<< 128) ||| 0x101101, (0x200 <<< 192) ||| (0x400000000 <<< 128) ||| 0x15000, (0x200c010002000000 <<< 128) ||| 0x144004, (0x1 <<< 192) ||| (0xc000042000000 <<< 128) ||| 0x4504, (0x300000400000 <<< 128) ||| 0x5]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,10,one,two⟩
def samples : List Nat := (List.replicate 2 [16,16,16,16,16,16,16,12,12,12,12,12,12,12,18,18,18,18,18,18,18,20,20,20,20,20,20,20,10,10,10,10,10,10,10,8,8,8,8,8,8,8,14,14,14,14,14,14,14,0,0,0,0,0,0,0,2,2,2,2,2,2,2]).flatten ++ [16,16,16,16,16,16,16,12,12,12,12,12,12,12,18,18,18,18,18,18,18,20,20,20] ++ (List.replicate 21 [151,201,189,192,153,172,173]).flatten ++ [151,201,189]
end SixRule28
namespace SixRule29
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200ca10462c00000 <<< 128) ||| 0x115505
def rs : List Nat := [(0x2008010000000000 <<< 128) ||| 0x100000, (0x4000040000000 <<< 128) ||| 0x500, (0x400000000 <<< 128) ||| 0x15000, (0x800000 <<< 128) ||| 0x101101, (0x2000200020400000 <<< 128) ||| 0x10405, (0xc000002000000 <<< 128) ||| 0x4004, (0x200000400000 <<< 128) ||| 0x5]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,9,one,two⟩
def samples : List Nat := (List.replicate 3 [20,20,20,20,20,20,8,8,8,8,8,8,12,12,12,12,12,12,10,10,10,10,10,10,16,16,16,16,16,16,14,14,14,14,14,14,0,0,0,0,0,0,2,2,2,2,2,2]).flatten ++ [20,20,20,20,20,20] ++ (List.replicate 25 [162,151,189,179,178,150]).flatten
end SixRule29
namespace SixRule32
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0x2000b30060c00000 <<< 128) ||| 0x140501
def rs : List Nat := [(0x1 <<< 192) ||| (0x120000000000 <<< 128) ||| 0x40000, (0x2000010000000000 <<< 128) ||| 0x140000, (0x800000 <<< 128) ||| 0x100101, (0x1 <<< 192) ||| (0x40000000 <<< 128) ||| 0x500, (0x2000300020400000 <<< 128) ||| 0x401, (0x2000200020000000 <<< 128) ||| 0x400]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,7,one,two⟩
def samples : List Nat := (List.replicate 7 [18,18,18,18,20,20,20,20,8,8,8,8,0,0,0,0,10,10,10,10]).flatten ++ [18,18,18,18,20,20,20,20,8,8] ++ (List.replicate 37 [151,192,172,189]).flatten ++ [151,192]
end SixRule32
namespace SixRule34
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x201 <<< 192) ||| (0x200cb30462c00000 <<< 128) ||| 0x155505
def rs : List Nat := [(0x300000400000 <<< 128) ||| 0x5, (0x2008010000000000 <<< 128) ||| 0x140000, (0x200 <<< 192) ||| (0x400000000 <<< 128) ||| 0x15000, (0x800000 <<< 128) ||| 0x101101, (0x1 <<< 192) ||| (0xc000042000000 <<< 128) ||| 0x4504, (0x2000200020000000 <<< 128) ||| 0x10400, (0x201 <<< 192) ||| (0x4120040000000 <<< 128) ||| 0x40500]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,10,one,two⟩
def samples : List Nat := (List.replicate 2 [0,0,0,0,0,0,0,20,20,20,20,20,20,20,12,12,12,12,12,12,12,2,2,2,2,2,2,2,14,14,14,14,14,14,14,16,16,16,16,16,16,16,18,18,18,18,18,18,18,8,8,8,8,8,8,8,10,10,10,10,10,10,10]).flatten ++ [0,0,0,0,0,0,0,20,20,20,20,20,20,20,12,12,12,12,12,12,12,2,2,2] ++ (List.replicate 21 [151,179,173,189,172,201,158]).flatten ++ [151,179,173]
end SixRule34
namespace SixRule35
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200 <<< 192) ||| (0x2020f30424c00000 <<< 128) ||| 0x151041
def rs : List Nat := [(0x20400004000000 <<< 128) ||| 0x40, (0x300000400000 <<< 128) ||| 0x1, (0x200 <<< 192) ||| (0x20120000000000 <<< 128) ||| 0x40000, (0x2000010000000000 <<< 128) ||| 0x140000, (0x200 <<< 192) ||| (0x400000000 <<< 128) ||| 0x11000, (0x2000200020000000 <<< 128) ||| 0x10040, (0x400000800000 <<< 128) ||| 0x101001]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,8,one,two⟩
def samples : List Nat := (List.replicate 4 [18,18,18,18,18,18,6,6,6,6,6,6,16,16,16,16,16,16,0,0,0,0,0,0,20,20,20,20,20,20,12,12,12,12,12,12]).flatten ++ [18,18,18,18,18,18] ++ (List.replicate 25 [181,172,201,173,189,174]).flatten
end SixRule35
namespace SixRule36
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200ce10466c00000 <<< 128) ||| 0x115555
def rs : List Nat := [(0x200000400000 <<< 128) ||| 0x5, (0x400004000000 <<< 128) ||| 0x50, (0x4000040000000 <<< 128) ||| 0x500, (0x400000000 <<< 128) ||| 0x15000, (0xc000002000000 <<< 128) ||| 0x4014, (0x400000800000 <<< 128) ||| 0x101101, (0x2008210020000000 <<< 128) ||| 0x110440]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,11,one,two⟩
def samples : List Nat := (List.replicate 3 [2,2,2,2,2,4,4,4,4,4,14,14,14,14,14,0,0,0,0,0,8,8,8,8,8,12,12,12,12,12,6,6,6,6,6,10,10,10,10,10,16,16,16,16,16,20,20,20,20,20]).flatten ++ (List.replicate 30 [162,178,174,173,179]).flatten
end SixRule36
namespace SixRule38
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x2008e10426c00000 <<< 128) ||| 0x115055
def rs : List Nat := [(0x2008010000000000 <<< 128) ||| 0x100000, (0x400004000000 <<< 128) ||| 0x50, (0x400000000 <<< 128) ||| 0x15000, (0x400000800000 <<< 128) ||| 0x101001, (0x8000002000000 <<< 128) ||| 0x4014, (0x2000200020400000 <<< 128) ||| 0x10045]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,9,one,two⟩
def samples : List Nat := (List.replicate 4 [20,20,20,20,12,12,12,12,4,4,4,4,14,14,14,14,6,6,6,6,16,16,16,16,0,0,0,0,2,2,2,2]).flatten ++ [20,20,20,20,12,12,12,12,4,4,4,4,14,14,14,14,6,6,6,6,16,16] ++ (List.replicate 37 [162,174,179,189]).flatten ++ [162,174]
end SixRule38
namespace SixRule39
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x1 <<< 192) ||| (0x202cf30066c00000 <<< 128) ||| 0x140555
def rs : List Nat := [(0xc000002000000 <<< 128) ||| 0x14, (0x20400004000000 <<< 128) ||| 0x50, (0x300000400000 <<< 128) ||| 0x5, (0x2000200020000000 <<< 128) ||| 0x440, (0x2008010000000000 <<< 128) ||| 0x140000, (0x400000800000 <<< 128) ||| 0x100101, (0x1 <<< 192) ||| (0x24120040000000 <<< 128) ||| 0x40500]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,10,one,two⟩
def samples : List Nat := (List.replicate 2 [4,4,4,4,4,4,4,2,2,2,2,2,2,2,6,6,6,6,6,6,6,0,0,0,0,0,0,0,20,20,20,20,20,20,20,10,10,10,10,10,10,10,18,18,18,18,18,18,18,8,8,8,8,8,8,8]).flatten ++ [4,4,4,4,4,4,4,2,2,2,2,2,2,2,6,6,6,6,6,6,6,0,0,0,0,0,0,0,20,20,20,20,20,20,20,10,10,10] ++ (List.replicate 21 [173,179,189,174,178,181,172]).flatten ++ [173,179,189]
end SixRule39
namespace SixRule44
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0xc00424800000 <<< 128) ||| 0x11040
def rs : List Nat := [(0x400004000000 <<< 128) ||| 0x40, (0x400000800000 <<< 128) ||| 0x1000, (0x20000000 <<< 128) ||| 0x10040, (0x400000000 <<< 128) ||| 0x11000]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,4,one,two⟩
def samples : List Nat := (List.replicate 16 [6,6,6,12,12,12,16,16,16]).flatten ++ [6,6,6,12,12,12] ++ (List.replicate 50 [174,157,162]).flatten
end SixRule44
namespace SixRule49
open BaseCircuit SixPrice SixMonotone ColourReflection
def d : Nat := (0x200 <<< 192) ||| (0x830400800000 <<< 128) ||| 0x141000
def rs : List Nat := [(0x200 <<< 192) ||| (0x400000000 <<< 128) ||| 0x1000, (0x200 <<< 192) ||| (0x20000000000 <<< 128) ||| 0x40000, (0x800000 <<< 128) ||| 0x101000, (0x10000000000 <<< 128) ||| 0x140000]
def one : List Nat := (combine d rs rs).eraseDups
def two : List Nat := (combine d one rs).eraseDups
def rule : Rule := ⟨d,rs,4,one,two⟩
def samples : List Nat := (List.replicate 16 [12,12,12,18,18,18,20,20,20]).flatten ++ [12,12,12,18,18,18] ++ (List.replicate 50 [201,151,168]).flatten
end SixRule49
namespace SixFine
open SixMonotone SixPrice ColourReflection BaseCircuit
def offsetBlock (i : Nat) : Nat :=
  (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (packWord (packWord 0x1407c0f 0xe010040030060080) 0x10140150040080a002) else (if i < 2 then (packWord (packWord 0x5604001 0x400c0180b01601c0) 0x80200402c01801025) else (packWord (packWord 0x80183f 0x80e0380081100c0d60) 0x380f03100400805000))) else (if i < 4 then (packWord (packWord 0x1001044 0x88300c028020440380) 0x80020180040180a006) else (if i < 5 then (packWord (packWord 0x1406805 0x21be028020040082) 0xd41100000c24401030) else (packWord (packWord 0x1c01801 0x6004010030020043) 0xf4010001e202874812)))) else (if i < 9 then (if i < 7 then (packWord (packWord 0x25607808 0x2004494908020144) 0x347f81600402001010) else (if i < 8 then (packWord (packWord 0x300389b 0x80e00c060031310100) 0x10040020180300112d) else (packWord (packWord 0x2ce55c03 0x2008544000080045) 0x2c0100a02c4fc10002))) else (if i < 10 then (packWord (packWord 0x2e25a40f 0xe0040582201202c0) 0x480300c00000801000) else (if i < 11 then (packWord (packWord 0x306018bc 0x80e028008011750040) 0x282201001400804004) else (packWord (packWord 0x801801 0x1a30a018060040380) 0x101301204401001004))))) else (if i < 18 then (if i < 15 then (if i < 13 then (packWord (packWord 0x2002801 0x2c008000020000000) 0x82600031a03002004) else (if i < 14 then (packWord (packWord 0xc03002 0x2e3460080200801c0) 0x6807016030684c9806) else (packWord (packWord 0x403001 0x235e010d58020040) 0x280202402869c01014))) else (if i < 16 then (packWord (packWord 0x140080b 0x20340481f0080180) 0x381000400401012002) else (if i < 17 then (packWord (packWord 0x540900d 0x40580080800a0040) 0x282401401800801000) else (packWord (packWord 0x406809 0x360147340600e0140) 0x30020240106fcdc806)))) else (if i < 21 then (if i < 19 then (packWord (packWord 0x1c02008 0x1e50040a00f0063c27) 0x74ed82003c0180b016) else (if i < 20 then (packWord (packWord 0x416803 0x1ff3f6028020043ee0) 0x500b00a0007c42a002) else (packWord (packWord 0x1c01800 0x1a0040080600401c8) 0x240600400802100816))) else (if i < 23 then (if i < 22 then (packWord (packWord 0x401801 0xc0040080000400c0) 0x80220f41a0381901e) else (packWord (packWord 0x44e08800 0x20340200203a0240) 0x200d0080040c80c00a)) else (if i < 24 then (packWord (packWord 0x803004 0x209c080290160240) 0x180a00002814005002) else (packWord (packWord 0x280a91a 0x824044008170100140) 0x280102603800918800)))))) else (if i < 38 then (if i < 31 then (if i < 28 then (if i < 26 then (packWord (packWord 0x1800008 0x4004040040040100) 0x20010200180380d05c) else (if i < 27 then (packWord (packWord 0x180f13c 0x8020d4000010140409) 0xac0103a0149351b81c) else (packWord (packWord 0x801e803 0x2000070180080280) 0x20040001900b014))) else (if i < 29 then (packWord (packWord 0x3401801 0x2020a540800c51a0) 0x294381c02000142a7b) else (if i < 30 then (packWord (packWord 0x2a805 0x14004038010260040) 0xd80000e07007002002) else (packWord (packWord 0x4af402 0x2b70101780729d0100) 0x380901e53601806014)))) else (if i < 34 then (if i < 32 then (packWord (packWord 0xc0080a 0x120980101d008024c) 0x257880a5aa00969802) else (if i < 33 then (packWord (packWord 0x300098d 0x80600cc3c070a60240) 0x700d01c01403803016) else (packWord (packWord 0xc00801 0xc662058130200040) 0x5821000000cac03323))) else (if i < 36 then (if i < 35 then (packWord (packWord 0x1008003 0xa0040101400266a0) 0x10200300100000b002) else (packWord (packWord 0x7008801 0x28048013410d01) 0xc00e022048ce408048)) else (if i < 37 then (packWord (packWord 0x40a002 0x34f004028030060040) 0x500a01a08c00803022) else (packWord (packWord 0x200401b 0xa0600a00301208cd) 0xd413373088049b5804))))) else (if i < 44 then (if i < 41 then (if i < 39 then (packWord (packWord 0x72a09004 0x271a020033870100) 0x1802006050e15bc81c) else (if i < 40 then (packWord (packWord 0x1400004 0x18000eb40b0100980) 0x380c06403001801006) else (packWord (packWord 0x240280a 0x3a0000000b0040040) 0x400200001004803008))) else (if i < 42 then (packWord (packWord 0x7aa00824 0x6008008023cd020e) 0xf40602a04401001056) else (if i < 43 then (packWord (packWord 0x3c19822 0x20100200901005c0) 0x50213db048020273d7) else (packWord (packWord 0x7f221815 0x2034010000600040) 0xf007014030038163f1)))) else (if i < 47 then (if i < 45 then (packWord (packWord 0x5817002 0x40b802000040040bc0) 0x1ffbfb0c40982000e) else (if i < 46 then (packWord (packWord 0x1800817 0x2008010140120140) 0x10030040240100101e) else (packWord (packWord 0x1415001 0x2400c0200c00000d0) 0x740840f00802010004))) else (if i < 49 then (if i < 48 then (packWord (packWord 0x6409823 0xa60280884801e0050) 0x8c0400203800a10800) else (packWord (packWord 0x8a60ca27 0x8020180000d0020080) 0xb8084311380080100c)) else (if i < 50 then (packWord (packWord 0xd27c0b 0x1c0040281609691a0) 0x880648701000a38c59) else 0x16))))))
def offset (i : Nat) := (offsetBlock (i/16) >>> (11*(i % 16))) &&& 2047
def slotsBlock (i : Nat) : Nat :=
  (if i < 90 then (if i < 45 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then (packWord (packWord (packWord (packWord 0x2b8b001 0x3b0009e00530000bb0) 0x35800008006b1000e) 0xb001400047f000ac00) 0x1340036e1bd5f0070d) else (packWord (packWord (packWord (packWord 0xfa004 0x3b006a90000e004b90) 0xf00059b000cc001d) 0xc0010909aa90010d00) 0x3e001b100671250c1)) else (if i < 3 then (packWord (packWord (packWord (packWord 0x6c1000 0x2c0022f006b5001de2) 0x426f00115001140062) 0x923b5303be60004e00) 0x230055f005ea00105) else (if i < 4 then (packWord (packWord (packWord (packWord 0x133000 0x9f000de0012e0053b0) 0x285001710064c0009) 0xb0069900119001e400) 0x602003fd0013904584) else (packWord (packWord (packWord (packWord 0x2ed894 0xc2004eb005380003a0) 0x2fd006380005b005f) 0xe0042400353405c109) 0x4a8000c80022400681)))) else (if i < 8 then (if i < 6 then (packWord (packWord (packWord (packWord 0x40e0005 0x4b0001a932a006b760) 0x2426c2ae0000336fb) 0x30f90378b05006d000) 0x5a90c8870004000023) else (if i < 7 then (packWord (packWord (packWord (packWord 0x423003 0x3d155d6004600055b0) 0xf00044079f30026) 0xc001350587c0025800) 0x10000900493004f2) else (packWord (packWord (packWord (packWord 0x36f004 0x6100149647570016f0) 0x19c20e100068c0010) 0xb9ae005b00061206) 0xb850ddc30021d00356))) else (if i < 9 then (packWord (packWord (packWord (packWord 0x12a000 0x430046680be66b8f80) 0x15e49e0067a0000) 0xc003bc04048001c500) 0x7190020600702003e0) else (if i < 10 then (packWord (packWord (packWord (packWord 0x24f000 0x200721003a5000780) 0x641000a8006150064) 0x7000600043a0020100) 0xba023c0002781fc3b) else (packWord (packWord (packWord (packWord 0x4926000 0xde05d2e005cd006e70) 0x52870132003e90056) 0x7230050e005dd00) 0x670000ea0758900335))))) else (if i < 16 then (if i < 13 then (if i < 12 then (packWord (packWord (packWord (packWord 0x4ef001 0x360067903b5e005c90) 0x212c000ad00432002e) 0x72a675004f3006d807) 0xc1d005260003309b32) else (packWord (packWord (packWord (packWord 0x3004 0xbc0044e61be8003e20) 0x29f00208003470047) 0x3015700049a0035100) 0x41858edb0059d00054)) else (if i < 14 then (packWord (packWord (packWord (packWord 0x3a001 0x4f005c200002001f30) 0x4706f24c4e33d004a) 0x47f40a3e92d006af00) 0x4950844f003a4006b7) else (if i < 15 then (packWord (packWord (packWord (packWord 0x60f005 0x4c003f201ca5001160) 0x3370049900ec806ee) 0xd108c4002fb001e000) 0x69b4c6ab000c70021f) else (packWord (packWord (packWord (packWord 0x6740600e 0x5f002c0005c0003ae7) 0x80de00012000c3002e) 0x8005bc0035e00feb00) 0x1f5003d6006f300cb9)))) else (if i < 19 then (if i < 17 then (packWord (packWord (packWord (packWord 0x126001 0x46004e9555ae0010c0) 0x53200055002951b62) 0xf0025e00ef60072e03) 0xdd30010b0009d00550) else (if i < 18 then (packWord (packWord (packWord (packWord 0x3d002 0x73004d90004b26e971) 0x30970c454005080043) 0x60004003c850023700) 0x9370037c0020a96ce7) else (packWord (packWord (packWord (packWord 0x114001 0x1a001c39073a005d70) 0x4f80006d004340059) 0x3990dc00272048ad00) 0xb4001130006127bac))) else (if i < 20 then (packWord (packWord (packWord (packWord 0x569006 0x9a0015700244001c20) 0x5c6000d7003550015) 0xa003330067e003f800) 0xaa0003b10f9200659) else (if i < 21 then (packWord (packWord (packWord (packWord 0x406005 0xaf00498005a10073a0) 0x342003d8005d00025) 0x5002c979e550045543) 0xdd6005550061e00247) else (packWord (packWord (packWord (packWord 0x3dae154e 0x88002d5000590034b0) 0x4bb000a2006850057) 0x24ea62004280070a00) 0xff600465266246b1c3)))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then (packWord (packWord (packWord (packWord 0x68e125 0x76000540067d6e6730) 0x6ca006780013c65e7) 0xb016a42499c0064f00) 0x29e353200035c13208) else (packWord (packWord (packWord (packWord 0x8a13048 0xb400049000e40007a0) 0x2f853ff007000043) 0xc002c2799540001100) 0x10f0072500631470ee)) else (if i < 25 then (packWord (packWord (packWord (packWord 0x73f3003 0x16015da00020005611) 0xf9eb0003e01d00005e) 0x1a9006bb0031100) 0x529006d10014c00549) else (if i < 26 then (packWord (packWord (packWord (packWord 0xc922000 0x4d00007005e8001970) 0x22a4d35c003590067) 0x3002b8005fb0032900) 0x5fd001a70058900725) else (packWord (packWord (packWord (packWord 0x420101 0x9b0000a0001d89f930) 0x30200055006b60003) 0x5006f50004c005fc00) 0x2320031c000f700343)))) else (if i < 30 then (if i < 28 then (packWord (packWord (packWord (packWord 0x4de000 0xe311151033a00030b0) 0x21c84cce0069c02b3) 0xd0021e003cb910b700) 0x170043501d6c173d2) else (if i < 29 then (packWord (packWord (packWord (packWord 0x122003 0x800252006dd004020) 0x4130064b003b40124) 0x4004710022d0245900) 0xe071fba0024100380) else (packWord (packWord (packWord (packWord 0x119a2007 0x140066e004a6004a50) 0x4e150ca900128000c) 0x2006080068001eec00) 0x5bd00518060e900407))) else (if i < 31 then (packWord (packWord (packWord (packWord 0x322f006 0x390012318220053c20) 0x1110a70a5299064e7) 0xd00146006d5005bb00) 0x39e006350052300039) else (if i < 32 then (packWord (packWord (packWord (packWord 0x1db000 0x9e108c42027d004580) 0x698367930003877cb) 0x70013c002e90012900) 0x900525000ad00063) else (packWord (packWord (packWord (packWord 0xe7718 0x8b003c215f9f005640) 0x900599002790017) 0xc5579673f05200) 0xb00e4b023b5005da))))) else (if i < 39 then (if i < 36 then (if i < 34 then (packWord (packWord (packWord (packWord 0x8d7f2004 0x42008b0000d8000f80) 0x5c40004a00475000c) 0x100431001a63b5e300) 0x395225d80156e00731) else (if i < 35 then (packWord (packWord (packWord (packWord 0x3521000 0x6c002f2002c8006f70) 0x6d40001d002f00066) 0x41ecc7000728372f00) 0x3a348d820010a0007d) else (packWord (packWord (packWord (packWord 0x4865d001 0x26005be0023f006e50) 0x4c700725002e2002b) 0xb00147006910062d43) 0xa0001980004f21742))) else (if i < 37 then (packWord (packWord (packWord (packWord 0xca006 0xec1651100021000c90) 0x4bf0adbb010a2000f) 0x40052d058600071000) 0x2cb0039d006e6003b1) else (if i < 38 then (packWord (packWord (packWord (packWord 0x4 0x890000005188000000) 0x6fa0a004cf0000) 0x2a403df40000000) 0x4d0000302604500000) else (packWord (packWord (packWord 0x47c216c6003280 0x576000ef00000066a) 0x100000000000070100) 0x4480061800014)))) else (if i < 42 then (if i < 40 then (packWord (packWord (packWord (packWord 0x8b005 0xe4006d600008053d40) 0x2e3000000048) 0x7003cf0070c005f300) 0x5de000f8) else (if i < 41 then (packWord (packWord (packWord (packWord 0x708000 0xcb0045700000000000) 0xd3000070405fc969ee) 0x36c7510046d0056e17) 0x4e0fa3a0000100000) else (packWord (packWord (packWord (packWord 0x57b157 0x49006fa005906df4a0) 0x24b0000000410003e) 0x6005fa00079001c400) 0x1240000000000))) else (if i < 43 then (packWord (packWord (packWord 0xfa6d02e49018e10 0x54e000000013f0069) 0x700036006320364600) 0x50200000040b800025) else (if i < 44 then (packWord (packWord (packWord (packWord 0x569 0xdd023c08eaa0000000) 0x1fb147657de9) 0xd000000062a0002500) 0xbd800263004f10042e) else (packWord (packWord (packWord (packWord 0x1a064000 0x2f900553000000) 0x581002984f78b0000) 0x500000045b00058000) 0x439000000000181720))))))) else (if i < 67 then (if i < 56 then (if i < 50 then (if i < 47 then (if i < 46 then (packWord (packWord (packWord (packWord 0x3a1006 0x61005eb00563023f50) 0x66f0000002e1) 0x6006b001c920054700) 0x40b002701289200601) else (packWord (packWord (packWord (packWord 0x468b5002 0x7c00000060b0000000) 0x51) 0x4005f700000004c692) 0x45000015006ed0018f)) else (if i < 48 then (packWord (packWord (packWord (packWord 0x63fc4000 0x630004fb004680) 0x1220012a001f60011) 0x44500000000002f) 0x4fa0040f5141f0051c) else (if i < 49 then (packWord (packWord (packWord (packWord 0xa9003 0xd4000005ff7b000520) 0x2360046c0052) 0x718000000047400) 0x3b0050d) else (packWord (packWord (packWord (packWord 0x3bd004 0xd8000a700000000000) 0x62c006a07ec9) 0xe00000006ab0025900) 0x8628400007545b5)))) else (if i < 53 then (if i < 51 then (packWord (packWord (packWord (packWord 0x3cb 0x3d005f6003bb000710) 0x35f089e53352d0041) 0xd005ad005cc001c700) 0x6b31282b00133004db) else (if i < 52 then (packWord (packWord (packWord (packWord 0x4 0xdd0037400042000090) 0x69300000006d3764a) 0xf0cd9200000004e800) 0x249000000048d) else (packWord (packWord (packWord (packWord 0x657015 0x714781300000000000) 0x66c93a3) 0xb000000020b0001600) 0x1940052e00477))) else (if i < 54 then (packWord (packWord (packWord (packWord 0x4 0xc000725000bf687000) 0x69600001004640062) 0x70c18b62ac50004600) 0xb100412000fe003f9) else (if i < 55 then (packWord (packWord (packWord (packWord 0x1e35002 0xa100348000d20053a0) 0x4b7000000d6420005) 0xc0038e004620038f00) 0x363005450032e) else (packWord (packWord (packWord (packWord 0x56001 0x2e003e10000f0065b0) 0x4700028006bd11fd) 0x50000a00000004a900) 0x2f100ebb000005ea0e))))) else (if i < 61 then (if i < 58 then (if i < 57 then (packWord (packWord (packWord (packWord 0xc5001 0xe0071e002ca0003c0) 0x1e12000000044c000c) 0x40008e000df005a700) 0x5f00008600672) else (packWord (packWord (packWord (packWord 0x59402c 0xa100453002b6000000) 0x650000000011b0035) 0x2010820004f001cd00) 0x425000000d5b800000)) else (if i < 59 then (packWord (packWord (packWord (packWord 0x55e000 0x30a6200000000650) 0x4e0000910061) 0xb00394023c07fa4900) 0x12003240000000068) else (if i < 60 then (packWord (packWord (packWord (packWord 0x5 0xe103c6f00000000f30) 0x33f08277003892083) 0x90064e004e60000a00) 0x5a500105000000056a) else (packWord (packWord (packWord (packWord 0x35d001 0x4d014bc00000001290) 0x5110000000022009b) 0xe00000006f00021500) 0x34000000005e60092b)))) else (if i < 64 then (if i < 62 then (packWord (packWord (packWord 0xcc0013901736000000 0xee0072e000000000) 0x9004a20000d0000100) 0x1b8005910000000694) else (if i < 63 then (packWord (packWord (packWord (packWord 0x2001e9 0x5c003b3000001a58d0) 0x6670000046189000c) 0xd069ca000002bbd000) 0x28400000006e4) else (packWord (packWord (packWord 0xb00503002d20051a0 0xd3006fd001d40020) 0x9000430013a155b647) 0xdc2005621c94900000))) else (if i < 65 then (packWord (packWord (packWord (packWord 0x5 0x5918a8d000310058d0) 0xf34003a01c7320000) 0x4bd000000036100) 0x1e004ba023b57abfd) else (if i < 66 then (packWord (packWord (packWord (packWord 0x584002 0x4a023b500000000000) 0xf600517004080000) 0x95153000010002944) 0xd33000000004d00546) else (packWord (packWord (packWord (packWord 0x8000 0x644000000) 0x5004da0045a0029) 0x7005bf010a8000cf49) 0xab3005ec0000d0037f)))))) else (if i < 78 then (if i < 72 then (if i < 69 then (if i < 68 then (packWord (packWord (packWord (packWord 0x86667015 0xd9000b900000000281) 0xffae000000177a0001) 0x3c60027d00) 0x2fa0065d000000f456) else (packWord (packWord (packWord (packWord 0x9595e006 0xdb0036400430035660) 0x616e00005) 0x6003bf00001001fe00) 0x2510047d00000004cb)) else (if i < 70 then (packWord (packWord (packWord (packWord 0xfbe6001 0x2005ff00000000000) 0x13b000ff000120000) 0xae7f0d5b30000000) 0x283002820014800069) else (if i < 71 then (packWord (packWord (packWord (packWord 0x3817d7 0x770013791d19000eb0) 0x460001f5dd790000) 0x10d100469006cd00) 0x20f000000000001577) else (packWord (packWord (packWord (packWord 0x51b000 0x8902c76002c51) 0x2e7b005d9006060006) 0x4004f5000ca0000000) 0xc600120)))) else (if i < 75 then (if i < 73 then (packWord (packWord (packWord (packWord 0x6f2005 0xa80000000067000000) 0x229000000000237df) 0xd001dd004900001800) 0x11f) else (if i < 74 then (packWord (packWord (packWord (packWord 0x3 0x120039800000000000) 0x44000000070b0e18) 0xf00000000d0000e305) 0x67400346005b983e56) else (packWord (packWord (packWord (packWord 0x15 0x6e000a400233422570) 0xe9f006b400287005e) 0x7000d6007110053700) 0x1890055a01cb0005e9))) else (if i < 76 then (packWord (packWord (packWord 0x6fe0004c000000 0x49b00000005b2003e) 0x50157000015001b400) 0x92000000000000000) else (if i < 77 then (packWord (packWord (packWord (packWord 0x5 0x850b9aa000000061f0) 0x179d0056601f9c000d) 0xe572000ec0028800) 0x63c0064d) else (packWord (packWord (packWord (packWord 0x5 0x210000000001002a00) 0x14b00000006ce0050) 0x100000000000000000) 0x429006580012100544))))) else (if i < 84 then (if i < 81 then (if i < 79 then (packWord (packWord (packWord (packWord 0x9c003 0xe32b50800437003e40) 0x7e5000000059) 0xc0004600676289d300) 0x6f40032200097032f9) else (if i < 80 then (packWord (packWord (packWord (packWord 0x49e359 0x4a00481000af000000) 0x83005a0004aa0000) 0x2e24000000063e00) 0x695003b20000000000) else (packWord (packWord (packWord (packWord 0x2fc19000 0x7) 0xb5e80000000427000d) 0xd0010399f400000000) 0x2aedd2e706))) else (if i < 82 then (packWord (packWord (packWord (packWord 0x60001 0x8300204804ac004781) 0x429175629312d80001) 0x70044b1751f0000000) 0x6dc006f90003d00020) else (if i < 83 then (packWord (packWord (packWord (packWord 0x14816d 0xd76387a0026e000e60) 0xf40026a004ff0058) 0x20058c000000067f00) 0xda000000a02d) else (packWord (packWord (packWord (packWord 0x5b8 0x6d0071d0005e45a690) 0x37a05fef0cd960005) 0x500000000fb006ef00) 0x4ca82fdf00000001f4)))) else (if i < 87 then (if i < 85 then (packWord (packWord (packWord (packWord 0x286005 0xd6004820058b8aa371) 0xe6976252b00000000d) 0x500054006330048400) 0x7004800000000505) else (if i < 86 then (packWord (packWord (packWord (packWord 0x45343007 0x3000274016a4000110) 0x100000006040026) 0xd00000006f8000fc02) 0x3b503540000e10014e) else (packWord (packWord (packWord (packWord 0x2ff006 0xad0066a0012d695ff0) 0x405f2f) 0xe4f16ad38000005c) 0xd7d003607e4dc97cb9))) else (if i < 88 then (packWord (packWord (packWord 0x1586000ed181dd0 0x5a300000000a00068) 0x900542006fc000e000) 0x71b631450000000571) else (if i < 89 then (packWord (packWord (packWord (packWord 0x172006 0x9200370003ac000080) 0x1200000000d4005a) 0xe5403b118690050b00) 0x1430069d00715002e5) else (packWord (packWord (packWord 0x3de00045000590 0x5f0064a009830020) 0x5000000035a003eb00) 0x4d340ce80057300000)))))))) else (if i < 135 then (if i < 112 then (if i < 101 then (if i < 95 then (if i < 92 then (if i < 91 then (packWord (packWord (packWord (packWord 0x385000 0x634002340005e0) 0x11600682006a50027) 0xa4140d005270061600) 0x5100450751cf0004e) else (packWord (packWord (packWord (packWord 0x3c6e1f8 0x8900653000000051e0) 0xa459065a5000930640) 0x307649001c10057900) 0x732006c068eda00000)) else (if i < 93 then (packWord (packWord (packWord (packWord 0x4fa001 0x3500651001e5000580) 0x20c001f80037b0000) 0x588c002c10b9f711) 0x25e000000012b0060b) else (if i < 94 then (packWord (packWord (packWord (packWord 0x138e1000 0x56b00027000000) 0x3c800081000080016) 0x500000000000027600) 0x10c000000039700000) else (packWord (packWord (packWord 0x5ca00000000000 0x4c2060a1000000113) 0x400000318c80000e00) 0x12d002a30000000706)))) else (if i < 98 then (if i < 96 then (packWord (packWord (packWord (packWord 0x2d9000 0x32004160027e0) 0x11e000420061) 0x7006b90020251c7200) 0x6ae0000000000001f0) else (if i < 97 then (packWord (packWord (packWord (packWord 0x1e6a007 0x200038c000000032d0) 0x725000020000076b8) 0x40067b0000001d4000) 0x483009540049d003b5) else (packWord (packWord (packWord (packWord 0x14a000 0x35b29a00191003b60) 0x0) 0x5740056f002cd00) 0x300000e1003d3444b6))) else (if i < 99 then (packWord (packWord (packWord (packWord 0x57e2d8 0x6903d9900018000000) 0xed1c0013d0000) 0x71201c920003300) 0x2e000000) else (if i < 100 then (packWord (packWord (packWord (packWord 0x3 0x624938e01fbc000009) 0xead004520046f0035) 0x4000da000000060a00) 0xf5006c70010e00000) else (packWord (packWord (packWord (packWord 0x878 0x160014a000000050a0) 0x840013e00000003d) 0x900000000000010200) 0x393000df0000000000))))) else (if i < 106 then (if i < 103 then (if i < 102 then (packWord (packWord (packWord (packWord 0x111001 0x1800675000fe003a80) 0x72f9048b53affe8bfa) 0xb0052b00219000b600) 0x662140580063700280) else (packWord (packWord (packWord (packWord 0xb53a1 0xb429f610063d072a04) 0xb13b900150029197b3) 0x70012b00014005cf5c) 0x6b70043f003aa0042a)) else (if i < 104 then (packWord (packWord (packWord (packWord 0x6a7001 0x190000000512000000) 0x4fe00732000000000) 0x67c438002717bd1200) 0x3326d0fb00087000d8) else (if i < 105 then (packWord (packWord (packWord (packWord 0x456001 0x700132001c03c5700) 0xef00614000510000) 0x83f500106002f800) 0x4ec0010f0000000000) else (packWord (packWord (packWord (packWord 0x210002 0xea9607e000003fe9c0) 0x1eb000e20057c0011) 0xe0000000294000a100) 0xf900000004e200000)))) else (if i < 109 then (if i < 107 then (packWord (packWord (packWord (packWord 0x3 0xb806427006d2000000) 0x5ba3f77) 0x7275bc000420000000) 0x9455b3500443) else (if i < 108 then (packWord (packWord (packWord (packWord 0x13a004 0x402cb6e004d5004c90) 0x35fd0033a01d3) 0x8000ce0056d000ff00) 0x42b000000000a0010a) else (packWord (packWord (packWord (packWord 0x21791005 0xc305d0238522000005) 0x9bdc00056003a90014) 0x60e0032f000b700) 0x38c97a005aa00588))) else (if i < 110 then (packWord (packWord (packWord (packWord 0x376d8000 0x3800f1c002620059a0) 0x1fa700efe0073d21eb) 0x6003360031a9898300) 0x160037e0066800128) else (if i < 111 then (packWord (packWord (packWord (packWord 0xb5f733c 0x6b0000000583001470) 0x47e00e6c0033) 0xb000c0000000000d00) 0x12f00000001000062f) else (packWord (packWord (packWord (packWord 0x70796000 0x6bf00000000003) 0xa8d9004f40003c005d) 0x4000000024c72e0f00) 0x136007091907300000)))))) else (if i < 123 then (if i < 117 then (if i < 114 then (if i < 113 then (packWord (packWord (packWord (packWord 0x131079 0x9800000000000051f0) 0x3e8005310000) 0x35b0e) 0xd54005ee0000000000) else (packWord (packWord (packWord (packWord 0x37023 0xb5002a80000000ecd0) 0x50081930b7f904f2) 0x202b3e000000062500) 0xb830033c0062b00052)) else (if i < 115 then (packWord (packWord (packWord (packWord 0x1bd001 0xbf000b800000000000) 0xf2c0005d0053d003f) 0xe0000000000005b600) 0x47607a4e005ed003ad) else (if i < 116 then (packWord (packWord (packWord (packWord 0x7a000 0xd2726e6000a3004720) 0x220006a6841fa006c) 0x600000000000000000) 0x392000340000000000) else (packWord (packWord (packWord (packWord 0x6 0x560000000000084630) 0x6d7006f6005e5006e) 0x911dbc4a2f1006cc00) 0x2b40045900058)))) else (if i < 120 then (if i < 118 then (packWord (packWord (packWord (packWord 0x25920007 0x270000066b23000770) 0x607002c300144000d) 0x341b32000000046a00) 0x565000000005b) else (if i < 119 then (packWord (packWord (packWord (packWord 0x45000 0x1f0030400142006c50) 0x61d000a4003ef0035) 0x70030114ebd0000000) 0x71c003c000f2d000bc) else (packWord (packWord (packWord 0x4b6cd00096003456 0xa60800000000178d11) 0xf00000000500000000) 0x42f00946002db0041a))) else (if i < 121 then (packWord (packWord (packWord (packWord 0x256006 0xff00649007d0003760) 0x588004ea71c4860058) 0x7002bf00000000db00) 0x747) else (if i < 122 then (packWord (packWord (packWord (packWord 0x3840f8 0xec0213d00000000000) 0x38c47007030000) 0x25019b080003000) 0x717004dc8e379) else (packWord (packWord (packWord (packWord 0x2da035 0xfc0050400000000000) 0x6e80024e00000000c) 0x700000000000000000) 0x5ce01586004ed000f7))))) else (if i < 129 then (if i < 126 then (if i < 124 then (packWord (packWord (packWord (packWord 0x19ca000 0x88d96000000c3290) 0x39f0000075d3) 0x30011a000000059700) 0x15200000006c3) else (if i < 125 then (packWord (packWord (packWord (packWord 0x4f0004 0xd0038d053d90007e0) 0x24d01d0) 0x5008b8810000000) 0x5f1005ef0052f00446) else (packWord (packWord (packWord (packWord 0xae87015 0x72003c5006ee000108) 0x1e0500000005350025) 0x3002993048f0000b00) 0x4d700383006b200000))) else (if i < 127 then (packWord (packWord (packWord (packWord 0x3b0009 0x4b0000000248003390) 0x2ad00000108350000) 0x379004a30000000) 0x2af006880002a003f0) else (if i < 128 then (packWord (packWord (packWord 0xba00e9f005d1005160 0x106001d3000250043) 0xe0041b000000063600) 0x112000d9002ee00000) else (packWord (packWord (packWord (packWord 0x6401d2 0xeb3e20700000000002) 0xedc500654002c40886) 0xf000201aefe01e4c00) 0x6a200000000f200405)))) else (if i < 132 then (if i < 130 then (packWord (packWord (packWord (packWord 0x6 0xa11e1755374d006260) 0x21000004dc180070) 0xf005e30a0280058600) 0x76700513040de0d641) else (if i < 131 then (packWord (packWord (packWord (packWord 0x1587000 0x54f0b46d000570) 0x2be00ff7004190907) 0xc00707003f10000000) 0x6d9004213d3bb00022) else (packWord (packWord (packWord (packWord 0x4feb0733 0x3100000001b7006be0) 0x377003ca005060000) 0x7882fb00aaa002f400) 0x3dd000e8101460904c))) else (if i < 133 then (packWord (packWord (packWord (packWord 0x687003 0x31003ee18136000be0) 0x40c02b3a0015902af) 0x200053000d70014100) 0x8f00245002120060c) else (if i < 134 then (packWord (packWord (packWord (packWord 0x275012 0xaf0024300000005780) 0x41f00000000d) 0x6004ae002b50050900) 0x4880a5f194fd900643) else (packWord (packWord (packWord (packWord 0x534004 0xe702b020ed190021b0) 0x55789be7000120013) 0x40067c005b30000000) 0x33400110000370011c))))))) else (if i < 158 then (if i < 146 then (if i < 140 then (if i < 137 then (if i < 136 then (packWord (packWord (packWord (packWord 0x5f532e 0x350d0440043d1c94a0) 0x1d1c428250011c0000) 0x42c01e0a051c400) 0x6b800000000c000149) else (packWord (packWord (packWord (packWord 0x52c001 0x550008e004b8009310) 0x4d200223006aa870e) 0x60000000026004e400) 0x2778573500225000b7)) else (if i < 138 then (packWord (packWord (packWord (packWord 0x48c002 0x68040ae005f2000000) 0x47d28b0011) 0x70008d00000097dc00) 0x95003df) else (if i < 139 then (packWord (packWord (packWord (packWord 0x41e004 0x110007b36032001580) 0x3ba00603000a60000) 0x8261400000006de15) 0xf3a006e26ed9a00000) else (packWord (packWord (packWord 0x5861067b2b1a5f10 0x27b0057000000000a) 0x913ee0000000000000) 0x577005ac004ea)))) else (if i < 143 then (if i < 141 then (packWord (packWord (packWord (packWord 0x7a4d8000 0x8b15c00022740db0) 0x6eb80000) 0x20000000018006cf06) 0xc820004709faa001e2) else (if i < 142 then (packWord (packWord (packWord (packWord 0x48b01d 0x65000000000d000020) 0xfd000d10022e0034) 0xa1ad6c000000003902) 0x3f5005c8002d400109) else (packWord (packWord (packWord (packWord 0x1242c2 0xfc0058e0048a19ec00) 0xe4855bf92005390000) 0xa7003230000000) 0x2bd003be00369079ea))) else (if i < 144 then (packWord (packWord (packWord (packWord 0x5cb007 0x220038a00010001a80) 0xfb0a6ea005f) 0x901c28058460044400) 0x1d795000000001e) else (if i < 145 then (packWord (packWord (packWord (packWord 0x23b5058 0x630000000000000470) 0x922830a002f660fa) 0xf8c23b004a80004a00) 0x1e3136dc141b000108) else (packWord (packWord (packWord (packWord 0x6ac003 0xf6001c60000003b460) 0x9f000000071a0000) 0x29153002210000000) 0x1f7000480012500492))))) else (if i < 152 then (if i < 149 then (if i < 147 then (packWord (packWord (packWord (packWord 0x5b1001 0xee0003f01572000010) 0x48f003030066b0033) 0x131002540012100) 0x90b0080c0002c0070e) else (if i < 148 then (packWord (packWord (packWord (packWord 0x1570065 0xe40041c003c1006220) 0x65500004000b) 0x200552041021bb4000) 0x1ce00f0a002170045d) else (packWord (packWord (packWord (packWord 0x127000 0x20e070887d00efc0) 0x26400000048ab0044) 0x7003a60007b0000000) 0x3f7006f1))) else (if i < 150 then (packWord (packWord (packWord (packWord 0x3ea007 0x25005f400000001d69) 0x980500027000190005) 0x30006f001010000000) 0x4510046b00000005b5) else (if i < 151 then (packWord (packWord (packWord (packWord 0x5d000 0x71600004000000) 0x1bcf01571000000026) 0x50045b006520489832) 0x1215a2a400a3700034) else (packWord (packWord (packWord (packWord 0x4fd004 0x4f000c9005db003c30) 0x45c002ac3be4b0060) 0x90014b000000000092) 0x67f000008f8ec023b5)))) else (if i < 155 then (if i < 153 then (packWord (packWord (packWord (packWord 0x4e5097 0x8100000005b80065a4) 0xbf85003b9003210043) 0x816538003f502b024e) 0xfeb005f802ae7000d9) else (if i < 154 then (packWord (packWord (packWord (packWord 0xc 0xba1581301572002400) 0x515000821d7560019) 0x1406f004940000001) 0xce2004850006f1921d) else (packWord (packWord (packWord (packWord 0x11d000 0xbd000a6001aa000745) 0x960100000000000000) 0x2b00032000f104) 0x1019a66e0060d00000))) else (if i < 156 then (packWord (packWord (packWord (packWord 0x5ab000 0x260000500078005980) 0x62100049000000014) 0x500000004e3003b700) 0xa1000180000000000) else (if i < 157 then (packWord (packWord (packWord (packWord 0x5 0x9e0c34d000bb073306) 0x63fa5239a002030066) 0x6004ee0dd5d0000000) 0x4be0026f0058f002d7) else (packWord (packWord (packWord (packWord 0x486003 0xa20002100000000fa0) 0x5b7006770b3615056) 0xf0037d0029d0000013) 0x6e10156e000ed002e1)))))) else (if i < 169 then (if i < 163 then (if i < 160 then (if i < 159 then (packWord (packWord (packWord (packWord 0x23c7000 0x53003c4000267922a0) 0x72035060055d00ec) 0x8004f9002ef1e1ad00) 0x65c000007cb66) else (packWord (packWord (packWord (packWord 0x1 0x10000100007000000) 0x1100000006a) 0x8002e400642001d500) 0x68400387002a25d474)) else (if i < 161 then (packWord (packWord (packWord (packWord 0x19798000 0x1030) 0x59f00000000000002) 0x20009900154155bf00) 0x5c734bfb001ff00000) else (if i < 162 then (packWord (packWord (packWord (packWord 0x50a400f 0x740012700000000000) 0x3f0001b001150003) 0x1001c8002cf0061c00) 0x5c5000000053f002d8) else (packWord (packWord (packWord (packWord 0x2d000 0x53c00665000006) 0x574d22cfa000c8006b) 0xa000ee000000000000) 0x6a30050c00414004fc)))) else (if i < 166 then (if i < 164 then (packWord (packWord (packWord (packWord 0x748005a9 0xa30052a0012c005190) 0x7f005c1399400000) 0x9d0002468) 0x9114ea60000000137) else (if i < 165 then (packWord (packWord (packWord (packWord 0xebd000 0x98a005680005f0) 0x551570f600125000a) 0xb000000d64e0002400) 0x2160031d) else (packWord (packWord (packWord (packWord 0x2d614d 0x2e0000000558101470) 0x11d328462dfa) 0x70036b0050f0066900) 0xaa000000030f00533))) else (if i < 167 then (packWord (packWord (packWord (packWord 0x4 0x49006cb437c68f1c52) 0x341f003f3003d20011) 0x2000000007c0012f00) 0x391003e70021100000) else (if i < 168 then (packWord (packWord (packWord (packWord 0x27003 0xfb0021a2d135000000) 0x23b500000002dd000b) 0x12231000160000c00) 0x6e3000bc004ac77591) else (packWord (packWord (packWord (packWord 0x17c 0x26001d90054a0588f0) 0x44d5808c003720000) 0x6e003ed0005c00) 0x57a02ae781310003f4))))) else (if i < 175 then (if i < 172 then (if i < 170 then (packWord (packWord (packWord (packWord 0xad19006 0xfb0000009d94000000) 0x700399000000000) 0x30071f0069e0031900) 0x70f7b000060156f) else (if i < 171 then (packWord (packWord (packWord 0x2300507003af000010 0x2d1048b7003680052) 0x200000003ff0040e03) 0x201000003926c060d7) else (packWord (packWord (packWord (packWord 0x6df1d3 0x17004d6001230028d0) 0x47b0068a002b10028) 0xc0b9bd004f69416b00) 0x3c9000000000000000))) else (if i < 173 then (packWord (packWord (packWord (packWord 0x1ed 0x2a00396001045625d0) 0x1200000f0058a0000) 0xb6d64f001180004800) 0x57d0000f000ab08f61) else (if i < 174 then (packWord (packWord (packWord (packWord 0x26908c 0xa30038b0072c005430) 0xed2000000102) 0xe00000000610024600) 0x610000a2023b5048ac) else (packWord (packWord (packWord (packWord 0x441003 0x9003c6d005b4002570) 0x4df000000010) 0xd0042d00000003a700) 0x646006c85fa1500000)))) else (if i < 178 then (if i < 176 then (packWord (packWord (packWord (packWord 0xe005 0xa4530b5943f1003fa0) 0x4ab00705000a30051) 0x39b000000069000) 0x108000f9002a500463) else (if i < 177 then (packWord (packWord (packWord (packWord 0x116b7000 0x5dc064980) 0x15290000006eb60000) 0xebb9740e0000000) 0x378000040000f00660) else (packWord (packWord (packWord (packWord 0x343 0xdc0000401e06005670) 0x2b001cc18941000e) 0x52981500000005924a) 0xa160004b0064800000))) else (if i < 179 then (packWord (packWord (packWord (packWord 0x23b5007 0x130027f01571000000) 0x68d000b8002fe0000) 0x6eb000dc6088800) 0x1f000007399300426) else (if i < 180 then (packWord (packWord (packWord (packWord 0x59005 0xe2005240057f003820) 0x66d0011b0002487ad) 0x4000000014e4cc4100) 0x4d11b650006000065f) else 0x60022c0003600214))))))))
def slots (i : Nat) := (slotsBlock (i/16) >>> (20*(i % 16))) &&& 1048575
def gradeRowBlock (i : Nat) : Nat :=
  (if i < 228 then (if i < 114 then (if i < 57 then (if i < 28 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then (packWord (packWord 0x102fefd 0x40a8bf57000000) 0xffff000000000000) else (if i < 2 then (packWord (packWord 0xa00042061df9 0x8000050f7af040002) 0x1f9fe0000b0044ffb) else (packWord (packWord 0xeb2214dd 0x801428eb57402008) 0xb7df02002121dcde))) else (if i < 5 then (if i < 4 then (packWord (packWord 0x41aabe55 0x100044ffab084000) 0x11f7ae000081027efd) else (packWord (packWord 0x80007fff 0xeb72148d000016) 0x95e96a04010248f9b6)) else (if i < 6 then (packWord (packWord 0xbd4f42b0 0x85c80a377000034) 0x94cb6b00005c49a3b6) else (packWord (packWord 0x3596ca69 0x102ea2014dd1004a0) 0x904f6b06012168d896)))) else (if i < 10 then (if i < 8 then (packWord (packWord 0x801400eb7f 0x102ea70148d0c4102) 0x18f1a60000c0a83f57) else (if i < 9 then (packWord (packWord 0x48281480a357 0x80533fac40b00442) 0x920d6940a01c08a357) else (packWord (packWord 0x140069df8220 0x900421924e69a00243) 0x41cf900001397ec68))) else (if i < 12 then (if i < 11 then (packWord (packWord 0x80040f8b707 0x703f8fc0000bc) 0x4d43b20000f0ac0f53) else (packWord (packWord 0xc495290a126 0x400820179fe00005d) 0x4ba2b44020a38a1c55)) else (if i < 13 then (packWord (packWord 0xa20041271cd8 0x4020bfdf009014) 0x6ceb0308485491a326) else (packWord (packWord 0x5c08a3f7 0xe0200a0615d9008056) 0x3da9424220290194de))))) else (if i < 21 then (if i < 17 then (if i < 15 then (packWord (packWord 0x4020b80407db 0x44200a01b1de001040) 0xecbf03022061899c56) else (if i < 16 then (packWord (packWord 0x40942e0b916 0x84040b9b70600081c) 0x80e377e00002ae1d51) else (packWord (packWord 0x8400010f7af 0x4e9731688000081) 0x7eff0008fde70210))) else (if i < 19 then (if i < 18 then (packWord (packWord 0xe3221cdd 0x490ab6f000051404a9) 0xdb42200040eb32148d) else (packWord (packWord 0x401834a78b4 0x80952a6a55001081) 0x467ea900001797e868)) else (if i < 20 then (packWord (packWord 0x100040ffaf 0x14014bdea020100480) 0x906f6b0601e96a1094) else (packWord (packWord 0x1088ef77 0x14884820a357085000) 0x5f7aa0010eb62148d)))) else (if i < 24 then (if i < 22 then (packWord (packWord 0x21795e868 0x1405abda4020000000) 0xd8ff27000010d8ef27) else (if i < 23 then (packWord (packWord 0xa0ff0a0055 0xb65549aa000001a2fe) 0x580005aa5541221488) else (packWord (packWord 0xb0044bb20449 0x40203c94834b482014) 0x49a39640200902b6dd))) else (if i < 26 then (if i < 25 then (packWord (packWord 0x2000db2604d9 0xb1064ef90000ad) 0x652f908531784e028) else (packWord (packWord 0x1020000fefd 0x8000152f6ad0600e9) 0x2310dc040042a9b956)) else (if i < 27 then (packWord (packWord 0x800805077af 0x800030044ffb0000bc) 0xc0433f4800376b8094) else (packWord (packWord 0x80047bbb044 0x1094ef6b00008c) 0x4973b6081010c0e72f)))))) else (if i < 42 then (if i < 35 then (if i < 31 then (if i < 29 then (packWord (packWord 0xb94646b9 0x81016c1e12e000023) 0x20dcdf08000713f0ec) else (if i < 30 then (packWord (packWord 0x8a70758f 0x800022045dfb080041) 0xfab605a00042021dfd) else (packWord (packWord 0x80016ee4111a 0xe220090714d8840062) 0xa5195a0000e7a71858))) else (if i < 33 then (if i < 32 then (packWord (packWord 0x800070ac0f53 0x400c2a939564020ab) 0xda14050004e63119ca) else (packWord (packWord 0x1be4c41b2 0x4122aad8140580012e) 0x4c51b20000a70758f8)) else (if i < 34 then (packWord (packWord 0x220091254cda 0x4095ac0a136000047) 0xabb8540004b691496a) else (packWord (packWord 0x1084a4384b43 0xf1ae0e5102109c) 0xc3612c8600200559fa)))) else (if i < 38 then (if i < 36 then (packWord (packWord 0x2002101dcfe 0x42a03d01805ea60040) 0x719f80004e0301fcb) else (if i < 37 then (packWord (packWord 0xa0ff5a0005 0x42302945948a00015a) 0x74a58a00020100fefd) else (packWord (packWord 0x860060ad1952 0xe60000af19501084e0) 0x380f43023061cd9c02))) else (if i < 40 then (if i < 39 then (packWord (packWord 0x400b04d4bb2 0xa840421715a81404a8) 0xd94322800062ac1d53) else (packWord (packWord 0x8a412034558a 0xaa41413614880005ea) 0x70158a8840221555aa)) else (if i < 41 then (packWord (packWord 0xee4910960120 0x88406235158ae86002) 0x1715880004e871178a) else (packWord (packWord 0xf9ee0611 0x14fe2b01c000080) 0x27ffde220018f1c50))))) else (if i < 49 then (if i < 45 then (if i < 43 then (packWord (packWord 0x2820940e03d1 0x41220800b6dd0000e8) 0x60179f1094a4684b03) else (if i < 44 then (packWord (packWord 0x48600011b78e 0x84de3b2140004e1) 0x321ec92000c0061ff9) else (packWord (packWord 0x23594ca69 0x4820b44d039260009c) 0x4f03b040300844b78b))) else (if i < 47 then (if i < 46 then (packWord (packWord 0x2112dee40009 0x1120044fea9011280) 0x447ea981003c4f42b0) else (packWord (packWord 0x4020890236dd 0x8942221554a8a94242) 0x1514a80082573da840)) else (if i < 48 then (packWord (packWord 0xe84002bf1500 0xb85442830528a85442) 0x315a8884062bd1502) else (packWord (packWord 0x11adce522 0x2009493696c008000) 0x28ff578800235754a8)))) else (if i < 53 then (if i < 51 then (if i < 50 then (packWord (packWord 0x22049591486a 0x22019d6c4092230090) 0x274cd82220d18d0c52) else (packWord (packWord 0x3002023dcdc 0x2280513d8c4202296d) 0xc090160320608b9c54)) else (if i < 52 then (packWord (packWord 0x2102165dc8a 0x22001595c86a02017d) 0x6880960300a0235cdc) else (packWord (packWord 0x23019c6e4090 0x4a3935c68000018) 0x88e77708101383e46c))) else (if i < 55 then (if i < 54 then (packWord (packWord 0x82043491496a 0x8200250758f80000a0) 0x45ffb2102deb40049) else (packWord (packWord 0xa00456920969 0xe084123a0d4160088c) 0xe71310e00203ac1c51)) else (if i < 56 then (packWord (packWord 0xb3274cd8 0x8000172f68d1814a0) 0xc0472ba01442421da9) else (packWord (packWord 0x323fcdc 0x14014adca122008052) 0x3dad420020438bbc54))))))) else (if i < 85 then (if i < 71 then (if i < 64 then (if i < 60 then (if i < 58 then (packWord (packWord 0x8dd822275 0x840811376ac081011) 0x82e66d0202fcb50148) else (if i < 59 then (packWord (packWord 0x2303dcb40048 0x4010200f9fe000137) 0x96c86804000249f9b6) else (packWord (packWord 0x80002c4d53b2 0xa1065ef9080001) 0x12f6ed0004a1925e69))) else (if i < 62 then (if i < 61 then (packWord (packWord 0xa20454930968 0xa512124d48a900000) 0x946f6b03122065dc88) else (packWord (packWord 0x88ff77 0x942801176ac094200) 0x11f6ac7d0202ad8050)) else (if i < 63 then (packWord (packWord 0x8a553480412a 0x1c0040f8a3071c0040) 0xa8a35714880820e357) else (packWord (packWord 0x1af4e50b0 0x440b80d43b2148da2) 0x7049020080713e8e41)))) else (if i < 67 then (if i < 65 then (packWord (packWord 0x412fbed 0x5eb72148800015b) 0x76a4888e41201451aa) else (if i < 66 then (packWord (packWord 0x40201e95a14a 0x442fbbd32b485) 0x49480200b0ff4a0005) else (packWord (packWord 0xfedd00020120 0x8a552020558aab5740) 0x201488000056b5a94a))) else (if i < 69 then (if i < 68 then (packWord (packWord 0x132c2cd3c00 0x81553e2a4080811632) 0x614c880006b7914868) else (packWord (packWord 0x8000153f6ac 0xa20655910868000003) 0x77fc88011282657c88)) else (if i < 70 then (packWord (packWord 0x8800225055af 0xfedd01220000894262) 0xbd14008a5735804028) else (packWord (packWord 0xb94746b8 0x800023065cf9808472) 0x380d43800063ae1c51))))) else (if i < 78 then (if i < 74 then (if i < 72 then (packWord (packWord 0x156fea9 0x41febe010004b1) 0x524ea9080041fbb604) else (if i < 73 then (packWord (packWord 0x60019e4e01b0 0xa202450518f800484d) 0xb7b2000044bd1b42a0) else (packWord (packWord 0x40200a01b5de 0x48211648a19640200f) 0x3b0dc4420aa0511da))) else (if i < 76 then (if i < 75 then (packWord (packWord 0x4122bedd 0xc0202a0415db4024bc) 0x90034b4020b90606d9) else (packWord (packWord 0x11bdee420 0x82713c8e410006b5) 0x904a694122a2881c55)) else (if i < 77 then (packWord (packWord 0x8800235254ad 0x880062f815078e0020) 0x5151ae08523585c228) else (packWord (packWord 0x8f43201450a8 0xbd0e42f1000000) 0x20ffdf00000942f6bd)))) else (if i < 81 then (if i < 79 then (packWord (packWord 0x9084253a4a41 0x848d5932224080957) 0xd2a0240000c1aa3e55) else (if i < 80 then (packWord (packWord 0x148869168261 0x490ab6a0005500085d) 0x82a2751488c9222255) else (packWord (packWord 0x8142380546b8 0x7d0202fd80004808b7) 0xa200557d8a82340041))) else (if i < 83 then (if i < 82 then (packWord (packWord 0x47bf904028 0xc41831a70a40942c0) 0xb936040d43821070ac) else (packWord (packWord 0x901421c24e29 0x8d2712d86000046bd) 0x91422808d3572ca000)) else (if i < 84 then (packWord (packWord 0x512820578e8 0x81543c0b42a00112c0) 0xec3e01811630404ea9) else (packWord (packWord 0x8400285453ab 0x400e8f4130b0400a8) 0x5453ab0c000251f1ae)))))) else (if i < 99 then (if i < 92 then (if i < 88 then (if i < 86 then (packWord (packWord 0x4400809f3b6 0x840001567aa9a00043) 0x221cdd840068f4130b) else (if i < 87 then (packWord (packWord 0x400a20559fa 0xacc0533f0014b0) 0x804f6b80002c1c53e3) else (packWord (packWord 0x405c19a3a6 0x15e48a1b60004b4) 0x904b6b0000b85447ab))) else (if i < 90 then (if i < 89 then (packWord (packWord 0x2000dfb60049 0x80703c8f4300084c) 0xe1b316081034c4c32b) else (packWord (packWord 0x8000385447ab 0xbc1c43e30400c9) 0x763289140068dd8322)) else (if i < 91 then (packWord (packWord 0x408c1873a7 0x8b72748d0800c0) 0xf837070c00825171ae) else (packWord (packWord 0x40202b0094df 0xc00c2f931060c0042) 0xf9b106000083227cdd)))) else (if i < 95 then (if i < 93 then (packWord (packWord 0x890566da102 0x901404eb6b00004c) 0xb0b34f4600a9db1024) else (if i < 94 then (packWord (packWord 0x600e973108c 0x100004ffeb00008c) 0x1873e70600895370ac) else (packWord (packWord 0x210fce70108 0x8101787e068081016) 0xc5e12a00005c18a3e7))) else (if i < 97 then (if i < 96 then (packWord (packWord 0x800011766e89 0x800078fc07030000f8) 0xfc07031400488ca373) else (packWord (packWord 0xa8c0573f 0x1014a0c04f2b80403c) 0x1c43a300400801f7be)) else (if i < 98 then (packWord (packWord 0x48ccb03307 0x208bda74050040bc) 0x1d43a22000db760489) else (packWord (packWord 0x10280007efd 0x221fdde080000) 0x70f78f08905068a707))))) else (if i < 106 then (if i < 102 then (if i < 100 then (packWord (packWord 0x840001867a79 0x400e2a5195a00109a) 0xc2652d004085387a87) else (if i < 101 then (packWord (packWord 0x890706c8703 0x484cb1b3060084b4) 0x104b6b04005849a3b6) else (packWord (packWord 0x40081867a79 0x2010dfe60009484037) 0x3b8084840001d67a29))) else (if i < 104 then (if i < 103 then (packWord (packWord 0x80503caf43 0x8cce13316002083) 0x8a7c550001eee4111a) else (packWord (packWord 0x18e4871b6 0x600810378fc840022) 0x559fa040081d67a29)) else (if i < 105 then (packWord (packWord 0x840001067af9 0x4a0905f6b80003c) 0x4d43b2800011266ed9) else (packWord (packWord 0xa8004372148d 0x4a691596a0004b0) 0x904f6b04000049fbb6)))) else (if i < 110 then (if i < 108 then (if i < 107 then (packWord (packWord 0x202093de4c01 0x4c2fb3d800005) 0x1c7ae300000404fbfb) else (packWord (packWord 0x600818b7874 0x400c92632d960909b) 0x4e0421406827939804)) else (if i < 109 then (packWord (packWord 0x2840d73d0082 0x21005a64849b060089) 0xdb70240001cee0311e) else (packWord (packWord 0x2008c1171ee 0xa800425215ad080023) 0x70d48f20005fe2801d))) else (if i < 112 then (if i < 111 then (packWord (packWord 0x802011de6e01 0x80087ce50312802011) 0x8e6e51000085187ae7) else (packWord (packWord 0x1064ef9b 0xb2254dda480035) 0x3a82c50202ec3111cc)) else (if i < 113 then (packWord (packWord 0x4c24b3db 0x820020255dda000000) 0xc2ff3d8040153c6a83) else (packWord (packWord 0x6885907a07 0x208ad8750700005c) 0xe2a31d0800d53c22c3)))))))) else (if i < 171 then (if i < 142 then (if i < 128 then (if i < 121 then (if i < 117 then (if i < 115 then (packWord (packWord 0x92926d6d 0x85687a97000082) 0x207ddf00909a4a6525) else (if i < 116 then (packWord (packWord 0x2112dea40049 0x2909c4b6124000085) 0x907a6f02008c997166) else (packWord (packWord 0x4280b41f0960 0x14ee0b11e4600a1) 0x8b18747c0003af8050))) else (if i < 119 then (if i < 118 then (packWord (packWord 0x2020938e4c51 0x62201d95804a4290bc) 0x4f012004104225b9ca) else (packWord (packWord 0x20000342dcbd 0xf0a40e1a0141800062) 0x241ddb0008fce50312)) else (if i < 120 then (packWord (packWord 0x204289bd56 0x3042cdbd0244300a) 0x5b1ca00304245bd8a) else (packWord (packWord 0x400025929a6d 0x4202ac991164040042) 0x21b9de00204201bdde)))) else (if i < 124 then (if i < 122 then (packWord (packWord 0x2885c07a17 0x2082887d57482023) 0x50948f822060051dda) else (if i < 123 then (packWord (packWord 0x400b84d43b2 0x2800d76d0092482000) 0x50b78f0080921a6d65) else (packWord (packWord 0xae41401e11a0 0x8e41201c51a20000bc) 0xc43f30048fcb50302))) else (if i < 126 then (if i < 125 then (packWord (packWord 0x206897954802 0xe848169701200040b8) 0x547ba04091ac0e136) else (packWord (packWord 0xea6101161488 0x85c47a3b0001ef) 0xe610180000ecb4134b)) else (if i < 127 then (packWord (packWord 0x800d56c2293 0x1bf4e40b004085a) 0x81a176000085947a6b) else (packWord (packWord 0x806815946a03 0x202897c54812ea4915) 0xb600001405aad84122))))) else (if i < 135 then (if i < 131 then (if i < 129 then (packWord (packWord 0x8e4930944122 0xee61001e1180800005) 0x947a6b8e41603c1182) else (if i < 130 then (packWord (packWord 0x8000156c6a93 0x884836954122802815) 0xc46a1380083e844173) else (packWord (packWord 0x4202a4891974 0x4322280194dc822060) 0x8d1d526220990504da))) else (if i < 133 then (if i < 132 then (packWord (packWord 0x20084897976 0xc0aa3f550400c2) 0xab395400095ec0a136) else (packWord (packWord 0x1000a0944f6b 0x8905669a106028094) 0x1b6964000085c07a3f)) else (if i < 134 then (packWord (packWord 0x800005c47a3b 0x860938c44132e60918) 0xc60130400025c29a3d) else (packWord (packWord 0x405c09a3b6 0xe0200a0215dd1084c0) 0x382f43041042adb942)))) else (if i < 138 then (if i < 136 then (packWord (packWord 0x484da3b214 0x80854d1a326080040) 0x70b78f80487cb40303) else (if i < 137 then (packWord (packWord 0xe8200252158d 0x800c1fa3605089071) 0x2e86410080147ceb03) else (packWord (packWord 0x1000002fefd 0x4e2931c08016000000) 0x42ffbd002010ccef13))) else (if i < 140 then (if i < 139 then (packWord (packWord 0xf0240fdb 0x4860b005079a282094) 0x4f0390494236298094) else (packWord (packWord 0x10842438cb43 0x2120128ccc53e1220a) 0x414d9212012cccc13)) else (if i < 141 then (packWord (packWord 0x12ffed 0x20108cef530000c1) 0xa83e57800071ac0e53) else (packWord (packWord 0x40842e1b916 0x1080e03c0f430040f8) 0xad071220000312dced)))))) else (if i < 156 then (if i < 149 then (if i < 145 then (if i < 143 then (packWord (packWord 0x10c0ec3f03 0x80513eae41000058) 0x75a78a0840c0b93706) else (if i < 144 then (packWord (packWord 0x416a26819814 0x62961c098164808b7) 0xf200059080403c2f43) else (packWord (packWord 0x8481491e326 0x1c49e3b60040bc) 0xd43b2600013078cf8))) else (if i < 147 then (if i < 146 then (packWord (packWord 0x21681685c812 0xe96202151488212816) 0xc5c8120048fda70210) else (packWord (packWord 0x54ffab 0x2940562d8092a80042) 0x5715a8e82203551488)) else (if i < 148 then (packWord (packWord 0x3c0043a98056 0x4920b44f0290006814) 0x84eb13894262351488) else (packWord (packWord 0xa940563d0082 0x20000301dcfe8e4960) 0xb4110220000351dcae)))) else (if i < 152 then (if i < 150 then (packWord (packWord 0xe82002571588 0xee4900b611000502c2) 0xa9385481087ce70210) else (if i < 151 then (packWord (packWord 0x2900566d8092 0xa10242041cf90040bd) 0xf42b00902805076ad) else (packWord (packWord 0x89d806277 0x40142ceb93a80243) 0x5514a810042090cf6b))) else (if i < 154 then (if i < 153 then (packWord (packWord 0x61929a0c0461 0xe80816d70120e80a17) 0xd500200100bc4f42b0) else (packWord (packWord 0x4a8d95722 0x84080bf77040842) 0xc1b936e94a16950020)) else (if i < 155 then (packWord (packWord 0x4848b7b20005 0x3c0043f98006e84802) 0x97152008484091b726) else (packWord (packWord 0xea0305fc1000 0xe90a16d50020ee4100) 0xbe11000848f7b20005))))) else (if i < 163 then (if i < 159 then (if i < 157 then (packWord (packWord 0x884822955522 0xe94816950020fc9e03) 0x410020880823d75420) else (if i < 158 then (packWord (packWord 0x14884800a377 0xf8dc06030120fcdc02) 0x230100fcdc02030120) else (packWord (packWord 0x7cd883260001 0x40681490a30788dc32) 0x14522ead5142a0100))) else (if i < 161 then (if i < 160 then (packWord (packWord 0x88d472290502 0x880063ff14008e4160) 0xbc11020808f7a20055) else (packWord (packWord 0xe80203fd1400 0x808f7f20005a85456) 0x830128a81657c10028)) else (if i < 162 then (packWord (packWord 0x7c9883660001 0x102c0a83e55885432) 0x81452ae8d4122b0500) else (packWord (packWord 0x23001497c868 0x3017c6a8094030220) 0x21dcdcf8c806030120)))) else (if i < 167 then (if i < 165 then (if i < 164 then (packWord (packWord 0x1400688d8372 0x8103586c269360149) 0xdc80220a412130d48e) else (packWord (packWord 0x4808201797e 0x5aad85522000004) 0x92fb6d0641e93a1084)) else (if i < 166 then (packWord (packWord 0x9002272d48d 0x82063d8940720009b) 0x74448b0090006cff03) else (packWord (packWord 0x10f4af0b4 0x701a06a5894281017) 0xc4c02b00407f398086))) else (if i < 169 then (if i < 168 then (packWord (packWord 0x370148de8020 0x3296cc2901401407e) 0x2b8094490236698094) else (packWord (packWord 0x2380503f8c40 0x230494934868291016) 0x86c0690300a0035cfc)) else (if i < 170 then (packWord (packWord 0x84001295696a 0x410820579ea4000a3) 0x8a1c752000cb2614d9) else (packWord (packWord 0xa00657900869 0x60029d4d02b01400a8) 0x8943760000bd82427d))))))) else (if i < 199 then (if i < 185 then (if i < 178 then (if i < 174 then (if i < 172 then (packWord (packWord 0x80003874478b 0x8008070778f080000) 0x51f7ae740488db0320) else (if i < 173 then (packWord (packWord 0x8020728d0d52 0x800032254dda00408c) 0x3873870820c0d83707) else (packWord (packWord 0x20c2893d56 0xa20001255cda0004a2) 0x915d6a80013e6c4192))) else (if i < 176 then (if i < 175 then (packWord (packWord 0x22061019cde 0x200fcb7014802a035) 0x9c8560029cec03116) else (packWord (packWord 0x7032068d894 0x3022001dcfc00010f) 0x6af09400015f4aa0b4)) else (if i < 177 then (packWord (packWord 0x294fc2b014 0x1bf6e409000400d) 0x2af295480234688395) else (packWord (packWord 0x82217dde 0x202a0215cdc480035) 0x6a82950202ec2111dc)))) else (if i < 181 then (if i < 179 then (packWord (packWord 0x440b81d43a2 0x320481b14c4a000012) 0x95ed6a00018e687196) else (if i < 180 then (packWord (packWord 0x8440381c43a3 0xc40821971a6084107) 0x1af0a40c4942b0b106) else (packWord (packWord 0x4000269f996 0x640893b7084084007) 0x1bf0a40c48c2b13106))) else (if i < 183 then (if i < 182 then (packWord (packWord 0x2440db3f0080 0x2408c397186066889) 0x9370048440113e6a81) else (packWord (packWord 0x81136c4c12a 0x2211dde600080343ec) 0x3810844669a9921004)) else (if i < 184 then (packWord (packWord 0x840870e40b13 0x8400304c4bb30000b5) 0x4f4ab00408f0e50b12) else (packWord (packWord 0x2400db6f0090 0x4a4905b6b840011) 0x6e6a910000b54e4ab1))))) else (if i < 192 then (if i < 188 then (if i < 186 then (packWord (packWord 0x847e3b814 0x408c2e13916000947) 0xe2b8140004b4914b6a) else (if i < 187 then (packWord (packWord 0x1074af8b4 0x81763c89424629a1) 0xc21814062881c37814) else (packWord (packWord 0x8113786c068 0x303ec681094000007) 0x4bf8b400010648f9b6))) else (if i < 190 then (if i < 189 then (packWord (packWord 0x400824979b6 0x20084697996008173) 0x3e8c400004b5934a68) else (packWord (packWord 0x13694c96a 0xa401416e18902201dd) 0xb600480600816b7894)) else (if i < 191 then (packWord (packWord 0x8a1075ef 0x82007dff0102ea) 0x3014cd0405b290496a) else (packWord (packWord 0x8b5274ad 0x201fdfe000083) 0x27cfd800020045ffb)))) else (if i < 195 then (if i < 193 then (packWord (packWord 0x8000285457ab 0x85487ab7000083) 0x8a7c75800001067ef9) else (if i < 194 then (packWord (packWord 0x100265fd8a 0x4801201e97e041002) 0x5f9ea800060a41f5b) else (packWord (packWord 0x5c0020ae8351 0x651212cd88202b035) 0x4dc80200b0164de902))) else (if i < 197 then (if i < 196 then (packWord (packWord 0x108484386b43 0x1405a2d84922040492) 0x91696a0212fca50148) else (packWord (packWord 0x80942a6b55 0x900400926f69001080) 0x467fa90004b7934868)) else (if i < 198 then (packWord (packWord 0x1004a0004ffb 0x5c0020fe830100005c) 0xb2a34d001080447fab) else (packWord (packWord 0x2517d2c8082 0x2a511584c02a085102) 0x24f58a1004ec4903b2)))))) else (if i < 213 then (if i < 206 then (if i < 202 then (if i < 200 then (packWord (packWord 0x20005fb2804d 0x4b5924a69101480) 0xc06f2b100480006ffb) else (if i < 201 then (packWord (packWord 0x801422405dab 0x2014c0421fa9101482) 0xe16d0a0014b0404fab) else (packWord (packWord 0x92ff6d 0x1080a42c4b53321481) 0xe14c0a21005ea0805f))) else (if i < 204 then (if i < 203 then (packWord (packWord 0xb0144be20409 0x400d0af2b5045002) 0xdf9a200001494eb6b) else (packWord (packWord 0xf08603380c41 0xe284143b0940f0b40b) 0x4a0401f084023a0d41)) else (if i < 205 then (packWord (packWord 0x90b00b4e6401 0xe00002261dd9700c8c) 0xe303101080623c0d43) else (packWord (packWord 0x100022944d6b 0xb00643900c69706c87) 0x930800a82816860151)))) else (if i < 209 then (if i < 207 then (packWord (packWord 0x70068d4902b0 0x74058ada0120784487) 0x3b008070048c4b03b0) else (if i < 208 then (packWord (packWord 0x400428fb97 0xd4bf2b4084201) 0x11f6ac90002c4d43b2) else (packWord (packWord 0xb85643810428 0x794606298090365581) 0xa848029040053c6a83))) else (if i < 211 then (if i < 210 then (packWord (packWord 0x1000ad4f42b0 0x700e8de1021074078b) 0xd80020140522d8c922) else (packWord (packWord 0x90100be66409 0x1040042ceb93a94042) 0x1514a871068c4902b0)) else (if i < 212 then (packWord (packWord 0x5ca80000a357 0x3004c0020ff9220115) 0x94c86a01005c4ba2b4) else (packWord (packWord 0xa01609e956 0x109a80656f008040) 0x28bf57900022944d6b))))) else (if i < 220 then (if i < 216 then (if i < 214 then (packWord (packWord 0x60549c0b03a0 0x8854220155aa0000a8) 0x885777140482d96922) else (if i < 215 then (packWord (packWord 0x30c2cd3d02 0x9488427529021489aa) 0x544122148c82716902) else (packWord (packWord 0x3d0042f98006 0x4a9db56201400a9) 0x8b42740054b80147aa))) else (if i < 218 then (if i < 217 then (packWord (packWord 0x2002175dc8a 0xa856430114a83d0042) 0xa98056a956420114a8) else (packWord (packWord 0x54bc0943a2 0x50eb22148d085000) 0xf7af0154bc0b42a0)) else (if i < 219 then (packWord (packWord 0xb0544ba20409 0x360581f84802b81442) 0xc30528b81643c10428) else (packWord (packWord 0xe89613690400 0xaa1755c00028be5540) 0x8a0120aa5554820128)))) else (if i < 224 then (if i < 222 then (if i < 221 then (packWord (packWord 0x8801478e307 0x98502285452a000011) 0x96ee69881433c34428) else (packWord (packWord 0xa601404e19b0 0xc510204f1aa040082) 0x379fc04881261e916)) else (if i < 223 then (packWord (packWord 0x4802342883d5 0x4901205e96a041492) 0x81696a04849211696a) else (packWord (packWord 0x2229ddc40012 0xea61019e1400800005) 0x4c7ab30800546ca393))) else (if i < 226 then (if i < 225 then (packWord (packWord 0xab4340341488 0xab03407414888a6160) 0x9c1502eb2300dc1400) else (packWord (packWord 0x8a01255650a8 0x401834878b6080054) 0x2ca3d38a0121765488)) else (if i < 227 then (packWord (packWord 0x890532fa440 0x15e68a196aa0345) 0x5410a8ae41401611a8) else (packWord (packWord 0x4292b80d0560 0x4332284594884282b0) 0x1d0d600004e3331cc8))))))))) else (if i < 342 then (if i < 285 then (if i < 256 then (if i < 242 then (if i < 235 then (if i < 231 then (if i < 229 then (packWord (packWord 0x10e3621c8d 0x400030568fa9108d6f) 0x528020108dee500122) else (if i < 230 then (packWord (packWord 0x30b0cf4e0001 0xa2b4554b0800000000) 0x50ffaff68d08520120) else (packWord (packWord 0xa2b415494802 0x36fd8900400280b432) 0x494d0233a4845b4800))) else (if i < 233 then (if i < 232 then (packWord (packWord 0xa0035ffc00 0x2a0355dc80203b234) 0x4dc80003a0345fc800) else (packWord (packWord 0x16f969048002 0xb0824d7d0202b2b4) 0x4d480017e968168000)) else (if i < 234 then (packWord (packWord 0xf98e047102 0x12f1690480025cf823) 0x380041ef961048002) else (packWord (packWord 0x100dc4b22b4 0x810270ac0e510212fc) 0xe50108400030068ff9)))) else (if i < 238 then (if i < 236 then (packWord (packWord 0x4024be91014a 0xe23409431488623499) 0x41048a42202955948a) else (if i < 237 then (packWord (packWord 0x6a7595080082 0x803472410d8a632498) 0x5304882234d1c90c02) else (packWord (packWord 0x6b65941a0080 0x227ddd8000025c25a2) 0xd80102ea7501021488))) else (if i < 240 then (if i < 239 then (packWord (packWord 0x40201f97a048 0x432028579488a27d15) 0x82000080757e080182) else (packWord (packWord 0x30c2453d8a 0x4b61341e8080002043) 0x57bc88032060df9c00)) else (if i < 241 then (packWord (packWord 0x5c2102dca102 0x4a712104948a4a7135) 0xc80820071ce0c3182) else (packWord (packWord 0x148dea500122 0x810230044ef9427935) 0x84800202796d849002))))) else (if i < 249 then (if i < 245 then (if i < 243 then (packWord (packWord 0x723489c1040a 0x5ce82313800430a0cf) 0x5e0001a21441631c88) else (if i < 244 then (packWord (packWord 0xe82017df 0x1488a8654312148de2) 0x70090214884a15a162) else (packWord (packWord 0x5abda5420 0x1400a98a42751400a8) 0x884377085040adb702))) else (if i < 247 then (if i < 246 then (packWord (packWord 0xfefd01020000 0xe92216dd1cd840) 0x25a302a30240251cd8) else (packWord (packWord 0x1005a6d84922 0x3002077dc88148d6a) 0x5081220902c0f83605)) else (if i < 248 then (packWord (packWord 0x230490734c88 0xa31640611c88231690) 0x614c88100527dac820) else (packWord (packWord 0x237ddc820000 0x23459c3a408023559c) 0x2a40802336d0c90c00)))) else (if i < 252 then (if i < 250 then (packWord (packWord 0x3796c869000 0x33260cd9c00931240) 0xe10c089d0240a80000) else (if i < 251 then (packWord (packWord 0xb532024d488 0x3517c2e808001518e) 0x2e708043923c4d8000) else (packWord (packWord 0x5c0220ac8351 0x341243ed8800f1220) 0x2cd08003417c3e8080))) else (if i < 254 then (if i < 253 then (packWord (packWord 0x151de2e2080 0x2eb70148d021098) 0x81656e0641213cd882) else (packWord (packWord 0x148d2372c800 0x148888206357aa5755) 0x8000280351242ed880)) else (if i < 255 then (packWord (packWord 0xbe5741880020 0x335584aa4800330584) 0xfa4800148d2270c902) else (packWord (packWord 0x40b01c48a307 0x5c0220fc8301020090) 0x916d6e010282217cdc)))))) else (if i < 270 then (if i < 263 then (if i < 259 then (if i < 257 then (packWord (packWord 0x801432614d8a 0x921041e30c08221491) 0x614c8ab60540da0920) else (if i < 258 then (packWord (packWord 0x23061459c8a 0x42903d4d8002a21401) 0x615c8a22559d284082) else (packWord (packWord 0x518e2c7182 0x1082657d8a0212a0) 0x655c8803022075dc88))) else (if i < 261 then (if i < 260 then (packWord (packWord 0x2324d0db0c00 0x3a2345dc800803472) 0xc90d0292b0454b0800) else (packWord (packWord 0x651e92a1084 0x79ce84310206f931) 0x4c802002043dfbc00)) else (if i < 262 then (packWord (packWord 0x8511684e12a 0xb60741d80820b60549) 0xfa0000a900566d0092) else (packWord (packWord 0x2010db660489 0x1ab061048002325589) 0x20448a4942b6390084)))) else (if i < 266 then (if i < 264 then (packWord (packWord 0x3083ca7c05 0x4030a3ca1c05a21610) 0x614c88801011666e89) else (if i < 265 then (packWord (packWord 0x4850372b8084 0x1083627c8d000082) 0x707d8f0232e0cd1c00) else (packWord (packWord 0x4902b6690094 0x251fc2e0080005085) 0x287a870e10212cd082))) else (if i < 268 then (if i < 267 then (packWord (packWord 0x410f3ef080 0x3696c96900080553e) 0x2841820108cce33214) else (packWord (packWord 0x14b2614d8a 0xeb83104c00210b486) 0x49690200005ca0a35f)) else (if i < 269 then (packWord (packWord 0x10080027efd 0x840a0bf57045002) 0x2df98200515e2ca182) else (packWord (packWord 0x823460411d8a 0xe23401cb1c00823460) 0xc91d020000ec60139f))))) else (if i < 277 then (if i < 273 then (if i < 271 then (packWord (packWord 0xfedd00220100 0x62559d2a008032a485) 0x19484210a486196942) else (if i < 272 then (packWord (packWord 0x1ed960240102 0xfa9f05600000a66910) 0x960100f6fd09020000) else (packWord (packWord 0x1e51208c4122 0xba1745c8002096f809) 0x76000e84002371588))) else (if i < 275 then (if i < 274 then (packWord (packWord 0xeb7700881400 0x4070ab8a1405ea7501) 0x8a1400965009af6000) else (packWord (packWord 0x14452298c922 0x1455a28849228a5521) 0x2254888a7560881502)) else (if i < 276 then (packWord (packWord 0x36ad81504802 0xe94202bd1400a10242) 0x1cfd0040bd0e42b1) else (packWord (packWord 0x8add34004122 0xfe9f01400020ea5500) 0x2201005ed8a0270100)))) else (if i < 281 then (if i < 279 then (if i < 278 then (packWord (packWord 0x8a5574a0010a 0xea3715c00008ea7514) 0x82010836fd81004802) else (packWord (packWord 0x80007c6d0392 0x8800637714884820b5) 0x4f0290ead5150a0000)) else (if i < 280 then (packWord (packWord 0x840811176ae 0x800815276adfefd00) 0x201005e98a0670100) else (packWord (packWord 0x108fce70210 0xead715280000a90242) 0x5014ad09020050f6ad))) else (if i < 283 then (if i < 282 then (packWord (packWord 0x810222045cf9 0x100ea72148d364501) 0xb8c802a16a16950000) else (packWord (packWord 0xa902425514a8 0xa068169701009c5441) 0xaa00000000146ceb93)) else (if i < 284 then (packWord (packWord 0xfa9f05400020 0xc820010200008ad574) 0x280102dcdc01220000) else (packWord (packWord 0xa20040271dd8 0x9c0041aa00000250fc) 0xa701081ed920044122))))))) else (if i < 313 then (if i < 299 then (if i < 292 then (if i < 288 then (if i < 286 then (packWord (packWord 0x608b9a7405 0x4060ab9a1405aa5555) 0x80002802509c83612c) else (if i < 287 then (packWord (packWord 0xaa5540221588 0x408b32748da10042) 0x41cf9e94002bd1400) else (packWord (packWord 0x140482f96902 0x9e51208c4122dc8801) 0x220000145482a96902))) else (if i < 290 then (if i < 289 then (packWord (packWord 0xd92626d9 0xa982567d800022) 0x5dff960120dc4922) else (packWord (packWord 0x600c92330dc 0x294ec0b1160001be) 0x6c41920020f28d0d52)) else (if i < 291 then (packWord (packWord 0x640e933108c 0x80043690496b0008ec) 0xe513120020a38a5c55) else (packWord (packWord 0x8410230f58e 0xc410210f1ae2050df) 0xa600092040db260499)))) else (if i < 295 then (if i < 293 then (packWord (packWord 0x44bc91432a 0x8010752f0ac0c4142) 0xb8b1060441aa0451ba) else (if i < 294 then (packWord (packWord 0x8503485c32a 0x81035c7c22808d070) 0x2d870208404031b78e) else (packWord (packWord 0x115e4ca1a2 0x717f8e80414a2) 0x159ea0610e92310cc))) else (if i < 297 then (if i < 296 then (packWord (packWord 0x405d1fa2a0 0x584ca5b302001040) 0x64bf8b0014f0e80f03) else (packWord (packWord 0x4bdd34228 0x81117c6e028085081) 0x776a800505c0da3a2)) else (if i < 298 then (packWord (packWord 0x981000c4672b 0x49423639808400015f) 0x5ea0a00890716f8600) else (packWord (packWord 0x805038af47 0x8cce03317000010) 0x90ef6f00008c4873b7))))) else (if i < 306 then (if i < 302 then (if i < 300 then (packWord (packWord 0x400c22139de 0x800432904d6be0081e) 0x86017180086ce51312) else (if i < 301 then (packWord (packWord 0x4122880036dd 0x40203d968249482015) 0x4ba294800070240fdb) else (packWord (packWord 0xcc693396 0xc0203fdf608093) 0x1e0c61402827c39814))) else (if i < 304 then (if i < 303 then (packWord (packWord 0x40b01c4ca303 0x40681491a3065c2020) 0xdd8302000050b4af4b) else (packWord (packWord 0x804011266e99 0x640891370ac0101de) 0x4a20b40502820178fc)) else (if i < 305 then (packWord (packWord 0xc41c2b83106 0x84412a0451ba0c4182) 0x1071ae00509a82652d) else (packWord (packWord 0x8d0502da702 0x44a891572a804078) 0xad07128040380547ba)))) else (if i < 309 then (if i < 307 then (packWord (packWord 0x8414220159ea 0x610810378ec085010) 0x85e72a0840801177ae) else (if i < 308 then (packWord (packWord 0x80543c0943a2 0x801470e80f03801430) 0x404fab0410c2ad3942) else (packWord (packWord 0x81235c4c229 0x140dc1b22a400508c) 0xd73a20058cca53302))) else (if i < 311 then (if i < 310 then (packWord (packWord 0x4d6bb294 0x4821174aa094496200) 0x11b68c06012100d8fe) else (packWord (packWord 0x51b6ae49 0x4024bd920249413208) 0x44b6895c2021df8200)) else (if i < 312 then (packWord (packWord 0x482895822255 0x40a09d0a2255416a14) 0x91a20441b21c4ca201) else (packWord (packWord 0x14e68b196 0x4723b8dc0400e2) 0x2519da0600e95310ac)))))) else (if i < 327 then (if i < 320 then (if i < 316 then (if i < 314 then (packWord (packWord 0x4e0b01f4b 0xfc6d03920000f1) 0x260ed9200093764c89) else (if i < 315 then (packWord (packWord 0x81011c7e628 0x9520005f6a8000070) 0xb48f4b00004c69b396) else (packWord (packWord 0x428c2c13916 0x32964c298142629d1) 0xc408122601916c4892))) else (if i < 318 then (if i < 317 then (packWord (packWord 0x301246ad894 0x62919d4e002042803d) 0x980562281553c8842) else (packWord (packWord 0x7875878a 0x23011496c868220595) 0x90486a040082697996)) else (if i < 319 then (packWord (packWord 0x18dde722 0x19dfe620000079) 0x77868801505c0fa2a0) else (packWord (packWord 0x2313dca40048 0x20005fe3801c360589) 0xd8402201100046fea9)))) else (if i < 323 then (if i < 321 then (packWord (packWord 0x2b521484c028 0x230158768488370588) 0xda402022015974848a) else (if i < 322 then (packWord (packWord 0x23031494c868 0x2381503e8c40230594) 0x9248682a501584c02a) else (packWord (packWord 0x740689d90220 0x70058e4a01b00c4303) 0x18f0a410814a60a116))) else (if i < 325 then (if i < 324 then (packWord (packWord 0x600699710688 0x40ce8300343e68410) 0x3b0940a60450930968) else (packWord (packWord 0x952800576a8 0x400d1ff2a0e08613) 0x380c41600498730788)) else (if i < 326 then (packWord (packWord 0x71528c0902a0 0x4b9db4620a85657) 0x8100285804a53a02c1) else (packWord (packWord 0x70078f4800b0 0x70508c0b03a00004b8) 0xd94722a954420114a8))))) else (if i < 334 then (if i < 330 then (if i < 328 then (packWord (packWord 0x80147fab004 0x84416aa4111a00405d) 0xba2b41114a0c24e29) else (if i < 329 then (packWord (packWord 0x8060118e6e11 0xf9ef061008d156) 0x2ca1020640899b7024) else (packWord (packWord 0x48600010b78f 0x890516fa6000004a9) 0xd356280044e831178a))) else (if i < 332 then (if i < 331 then (packWord (packWord 0x610818b7864 0x47bfb840841462) 0xa1194a08d0142de302) else (packWord (packWord 0x805c7ca10302 0x803011ce6e010004f1) 0xfa0e010011cee4310a)) else (if i < 333 then (packWord (packWord 0x8600602519da 0xe620080711d8085854) 0x85a32240300840b78f) else (packWord (packWord 0xa802435014ad 0xe80002fa1505ae0040) 0x5311ac1080a03c4f43)))) else (if i < 338 then (if i < 336 then (if i < 335 then (packWord (packWord 0x60039f4c00b0 0xa00241041ef9a81056) 0xc6012960409c1b03a4) else (packWord (packWord 0xa81257840069 0x300643900c69600a8d) 0xe5121060429d0902b4)) else (if i < 337 then (packWord (packWord 0x6b72948d 0x400692292dd00006b) 0x2294dd00000850f7af) else (packWord (packWord 0xc1492c1612a 0x20005fb6804901026a) 0x2094dd4020238a9c55))) else (if i < 340 then (if i < 339 then (packWord (packWord 0x1005ce4821b2 0x860479b30048000417) 0x93e8680484d2392942) else (packWord (packWord 0x3116cae00409 0x181421c2c6291894e0) 0x680703861479e30008)) else (if i < 341 then (packWord (packWord 0x100cece10312 0xf0a4031a0c41108461) 0x3a8e411044ec1903a2) else (packWord (packWord 0x900421024ef9 0x10046d4b82b03106ca) 0xb0044910042192ce69)))))))) else (if i < 399 then (if i < 370 then (if i < 356 then (if i < 349 then (if i < 345 then (if i < 343 then (packWord (packWord 0x790606698090 0x100c6de3821010446d) 0xb82b010054f4aa0b0) else (if i < 344 then (packWord (packWord 0xad4f52b0 0x881032c0452f80402c) 0x1853a77804876b0090) else (packWord (packWord 0x2102c0041ef9 0x21005eb0804fb10642) 0x900c69800433924c69))) else (if i < 347 then (if i < 346 then (packWord (packWord 0x8084733a0c41 0x820431934c680040ad) 0xa52b588103382446d) else (packWord (packWord 0x60ff9f 0x1026a60949d21005a) 0x2484db0008ede71210)) else (if i < 348 then (packWord (packWord 0x81727e8d 0x40081027afd000081) 0x227edd0000885077af) else (packWord (packWord 0x1850a085472a 0x1401a2dc4922000010) 0x92ef6d0020818a7e55)))) else (if i < 352 then (if i < 350 then (packWord (packWord 0xcad5112a0400 0x1088ac144363080854) 0xd0a3270000ccb0334f) else (if i < 351 then (packWord (packWord 0x100420d0cf2b 0x8a55558200288a5530) 0x80452a8b1754c00028) else (packWord (packWord 0xea4914b60100 0x8e4920945122ea0b15) 0xd400204e48b1b30004))) else (if i < 354 then (if i < 353 then (packWord (packWord 0xea2305541088 0x4821b64c0192ee6100) 0x161188ec5c02230100) else (packWord (packWord 0xe87416830108 0x885472a1050ae83617) 0xc100088e416034118a)) else (if i < 355 then (packWord (packWord 0x4e08b1f30004 0xe8f4160b01005c24a0) 0xd90302e87402031588) else (packWord (packWord 0xad42403c1080 0xef4300bc10000101be) 0x4e40b0af43401410a8))))) else (if i < 363 then (if i < 359 then (if i < 357 then (packWord (packWord 0xaf41401410a8 0xb94242810428885633) 0x814428e8d613290400) else (if i < 358 then (packWord (packWord 0x885637814028 0x1697e96880003d) 0x4d42b2a85457810028) else (packWord (packWord 0xac40413e1080 0x2a1115c4c02a0e6961) 0x9090060e412138d086))) else (if i < 361 then (if i < 360 then (packWord (packWord 0xb84042830528 0xec4802230100ec4811) 0xb60000aa4140361588) else (packWord (packWord 0x860011976868 0x8480523d29428c1012) 0xc5612a88543681412a)) else (if i < 362 then (packWord (packWord 0x181001c6e629 0x9890406c2703861019) 0xc7602880011e4c61b2) else (packWord (packWord 0x90a0031e6c41 0x1080413eae4190400c) 0x1c63a310108ae4650b)))) else (if i < 366 then (if i < 364 then (packWord (packWord 0x11f4ee0b0 0x10000d4fe2b0100001) 0x96ee6990084ce52312) else (if i < 365 then (packWord (packWord 0x900003b66c49 0x100082b46d4b10084d) 0xe7a21010400d0ee2b1) else (packWord (packWord 0x920441b30c48 0xb01042c20d2990000c) 0x4d63b29000056c6a93))) else (if i < 368 then (if i < 367 then (packWord (packWord 0x4b0bb4f00004 0x409dbc22034084847) 0xb3b0041404a0494bb2) else (packWord (packWord 0xc49c2b03106 0x1cd9620481224e49b1) 0xb200041c9963468020)) else (if i < 369 then (packWord (packWord 0x484da2b215 0x844878a50312080947) 0xf2b00408495792a024) else (packWord (packWord 0x90956e6a01 0x1084257aca01849452) 0x29294200005820a7df)))))) else (if i < 384 then (if i < 377 then (if i < 373 then (if i < 371 then (packWord (packWord 0x31a6ce580001 0x84573ba8401084a5) 0x7a4a011890416ea601) else (if i < 372 then (packWord (packWord 0x890512aa645 0x4dce8210302b0b44f) 0x4a000104cc69338200) else (packWord (packWord 0x1c9861478220 0x80855d3a2241444a8) 0x9943222840d72e0091))) else (if i < 375 then (if i < 374 then (packWord (packWord 0x14dca8214302 0x94a5491a2241cd860) 0x583224a2835818056) else (packWord (packWord 0x1081cb622014 0x1cd8c127220014c849) 0x37a2000080157eea01)) else (if i < 376 then (packWord (packWord 0x14d84825a302 0x5dea2211800414cca9) 0x33420000014ff6b008) else (packWord (packWord 0x909440682f03 0xdd0a22f5189425) 0x6ac2011894a4684303)))) else (if i < 380 then (if i < 378 then (packWord (packWord 0x441ba0c41b2 0x4841313e868108441) 0x7aae0104949201696a) else (if i < 379 then (packWord (packWord 0x690f923004c 0x4801317e8680494b2) 0x1496a1cd94204a122) else (packWord (packWord 0xe0a01e0e0151 0x4cfdb3020014814b) 0x5ea02014914a4ca122))) else (if i < 382 then (if i < 381 then (packWord (packWord 0x48601419a386 0x48200152b68d4820b0) 0x54078b4c200251b18e) else (packWord (packWord 0xc0852d1a126 0x483035868249486015) 0xba294483034c4830b)) else (if i < 383 then (packWord (packWord 0xbc5c43a3 0x4e08b1a3005400085f) 0x83a0740400ba0d41f2) else (packWord (packWord 0x2800d72e00d1 0x1c98604483232800d7) 0x7e0081080855d2a225))))) else (if i < 391 then (if i < 387 then (if i < 385 then (packWord (packWord 0x1404a99a4261 0x1c986106826114884b) 0x17a0601404a8984363) else (if i < 386 then (packWord (packWord 0x480b205497a 0xc801251e12e148868) 0x1483637c8883360041) else (packWord (packWord 0x680f973000c 0x14814a48a1360680f9) 0x23005c04801303e87c))) else (if i < 389 then (if i < 388 then (packWord (packWord 0x1080a52e4a51 0x14c84831a306088015) 0x7ae2051080ac7c4303) else (packWord (packWord 0x14884963a214 0x1a2fe080055008015) 0x2aea5530a0cf0e0051)) else (if i < 390 then (packWord (packWord 0x5daa22418014 0x1488a967421014c849) 0x23a21414814b4aa034) else (packWord (packWord 0x41a21c08a255 0x800c070378f148848) 0x61a3165ca823438014)))) else (if i < 395 then (if i < 393 then (if i < 392 then (packWord (packWord 0xf6a809070050 0x412a26c19814492a14) 0x80a2556182921c0c61) else (packWord (packWord 0x80880d07727 0x60881837874060889) 0xd37024040882817976)) else (if i < 394 then (packWord (packWord 0x989a426525 0x88af07507800011) 0x7e6e8100088bf27405) else (packWord (packWord 0x881116ee61 0x80182fe75800011) 0x2e6ed18000300c4ff3))) else (if i < 397 then (if i < 396 then (packWord (packWord 0x883a27c55 0x880807f77000882) 0xa07d577d9a82240041) else (packWord (packWord 0x84840b1b706 0x800862a41d53008810) 0x14ef63008892126d65)) else (if i < 398 then (packWord (packWord 0x483814c4a303 0x48e01419a306486000) 0x1b79e00080080ff77) else (packWord (packWord 0xa08b5a7405 0x88080787707068081) 0x3787c06808953702c))))))) else (if i < 428 then (if i < 413 then (if i < 406 then (if i < 402 then (if i < 400 then (packWord (packWord 0x8080302c4f53 0xe885107a0700a08a) 0x58750780a0115e6e01) else (if i < 401 then (packWord (packWord 0x5dea22018014 0x880d63f214008001) 0x2afe5580a0110e6e51) else (packWord (packWord 0xa885407a17 0xa0830a7c55008080) 0x287f5700a082087d57))) else (if i < 404 then (if i < 403 then (packWord (packWord 0x104024bfcb 0x90406cbf0300a042) 0x9bd5600888c617316) else (packWord (packWord 0x610212558ca8 0x468fb970840c1) 0xbb360440300804b7cb)) else (if i < 405 then (packWord (packWord 0x701a00258fc 0x1050efaf5ca881) 0x222550850810276ad) else (packWord (packWord 0x5977a688 0x840811276ad000019) 0x8ae6751400698f8270)))) else (if i < 409 then (if i < 407 then (packWord (packWord 0x142ea30148d 0x448fbb7040183) 0x278fc002804c0fb17) else (if i < 408 then (packWord (packWord 0x680480fb17 0x94ad4912224140049) 0x8ea2717c0003ff8000) else (packWord (packWord 0xdd4b22b4 0x400814b7ab401425c) 0x9a2b401420801f6bc))) else (if i < 411 then (if i < 410 then (packWord (packWord 0xc08d2d32124 0x1cee2311c0408da) 0x8321740008cde33214) else (packWord (packWord 0x4e0ab1f10004 0x14884a17a1604e0ab1) 0xa1005484003a0d41f2)) else (if i < 412 then (packWord (packWord 0x416aa6911804 0x80003d5c42a30048cd) 0xb332040808d5d22225) else (packWord (packWord 0x80003d0c42f3 0x1c98614682217d9a82) 0x640001a900567e0081))))) else (if i < 420 then (if i < 416 then (if i < 414 then (packWord (packWord 0xa12816c54812 0xa900562e00d1412aa6) 0xc11814010adc802275) else (if i < 415 then (packWord (packWord 0x1cda61058220 0x81423c0d42b00d4bd2) 0x902024a16816954802) else (packWord (packWord 0xc00825371ac 0xd43c2b83004814278) 0xad0610010a5c80a275))) else (if i < 418 then (if i < 417 then (packWord (packWord 0x743e8381084 0xc49c3b23004844039) 0x1d42a20040dd1b22a4) else (packWord (packWord 0x840871e50a12 0x409c3e23814840031) 0x4d4ab2081137c6c028)) else (if i < 419 then (packWord (packWord 0x703e8681094 0x80087de50212008177) 0x3e8840472ba0c01814) else (packWord (packWord 0xd43821870a4 0xa5005a6f00900602e9) 0x2110dc0503824878b4)))) else (if i < 424 then (if i < 422 then (if i < 421 then (packWord (packWord 0x408fbf7 0x8533784c0280d4bc2) 0xb030048542380d42b0) else (packWord (packWord 0x80403d1d42a2 0x1404a9d94222040103) 0x4af8b40004b5914a6a)) else (if i < 423 then (packWord (packWord 0x4030348f8b4 0x5030248f8b404095b) 0xc2a0340d430218f0a4) else (packWord (packWord 0x94240b9b604 0x142f8ad06100142b8) 0x546b81c55a2884122))) else (if i < 426 then (if i < 425 then (packWord (packWord 0x1854a081472a 0x2152dea4000901008c) 0x4b72b401084ce3b214) else (packWord (packWord 0x543aa0450b8 0x1015e4aa0b40b4320) 0x30d48c0d430210f0ac)) else (if i < 427 then (packWord (packWord 0x85432a0450b8 0x602e971108c085211) 0x85e6280d4342b8b004) else (packWord (packWord 0x9d5722884020 0xa1005a760489995620) 0x81462881013e4e40b0)))))) else (if i < 442 then (if i < 435 then (if i < 431 then (if i < 429 then (packWord (packWord 0xa12012de4c01 0x800079fc06030001de) 0x4a21b409c294396204) else (if i < 430 then (packWord (packWord 0x408dac32134 0x8dc82237580013e) 0x4c41b2a120128e4c51) else (packWord (packWord 0x108cec100363 0x840c69320241a82a17) 0x8400511404a9984263))) else (if i < 433 then (if i < 432 then (packWord (packWord 0x81035c6c229 0x981421c24629840412) 0x936968800031044efb) else (packWord (packWord 0x90446d1b02a0 0xb1164ae00409989461) 0x6a06018c1412c36128)) else (if i < 434 then (packWord (packWord 0x900c6de30210 0xf1a602180c41848452) 0x3b29409084613a0e41) else (packWord (packWord 0x860679b10048 0x310442900c69b1064a) 0xb004490080563fa940)))) else (if i < 438 then (if i < 436 then (packWord (packWord 0xa11642401ca9 0x81016c7e12890046d) 0x4b02b0f90606690090) else (if i < 437 then (packWord (packWord 0x92906d6f 0x10c1ee3e01008095) 0x286a57001081447eab) else (packWord (packWord 0x90ff6f 0x1081427ead0112ea) 0x60148db00641000ef9))) else (if i < 440 then (if i < 439 then (packWord (packWord 0x909a086567 0x192946c6a01011200) 0x4fee9008092186d67) else (packWord (packWord 0x8095026a7d 0x800431924e69001081) 0x67ee90192146cea01)) else (if i < 441 then (packWord (packWord 0x1116a0c04e29 0x116b0404ea9018294) 0x286a550150dc0f22a0) else (packWord (packWord 0x1584ca7b200 0x11240ecbe01015cfc) 0xa302000116f0e80e01))))) else (if i < 449 then (if i < 445 then (if i < 443 then (packWord (packWord 0x919660680e01 0x911620c04e29045102) 0xcf9a201508c0f72a0) else (if i < 444 then (packWord (packWord 0x158cca73200 0x811670e80e01000000) 0x80ff7f91546c0b02a0) else (packWord (packWord 0xa1005a2604d9 0x910620904e69800039) 0x5446ab815c7ca30200))) else (if i < 447 then (if i < 446 then (packWord (packWord 0xbdc0423f 0x4b5904a6b1104a0) 0x924e6914014adea120) else (packWord (packWord 0x59292056868 0x85161281686821005e) 0xb2804d0004e1301ecb)) else (if i < 448 then (packWord (packWord 0x512c2ad3840 0x1921404ea6915d8c8) 0x272200919624684a01) else (packWord (packWord 0x516a20158e8 0x5120205f8e80111de) 0x4e20a04952b6290084)))) else (if i < 453 then (if i < 451 then (if i < 450 then (packWord (packWord 0x21194ee69 0x115be4a40a001115e) 0x4ea0a0051242adb840) else (packWord (packWord 0x11adcc42221 0x81153e4a40a0055382) 0xc78a08516220158e8)) else (if i < 452 then (packWord (packWord 0x1821428ea55 0x49691696a908421) 0x3a4e4190054e4a21b0) else (packWord (packWord 0x81014c4e32b 0x405c38a387082040) 0xd8b7070000b874478b))) else (if i < 455 then (if i < 454 then (packWord (packWord 0x600c973308c 0x10fee601090000fe) 0xb601490000d9762689) else (packWord (packWord 0x80077698096 0x20abda5405881036) 0xc0412f0040bc1943a6)) else (if i < 456 then (packWord (packWord 0xf874078b 0xc004271b18e0600e1) 0x318fc084077398086) else (packWord (packWord 0x200093264cd9 0x81070e4870b00404c) 0x39b38608004172b68d))))))))))
def gradeRow (i : Nat) := (gradeRowBlock (i/4) >>> (48*(i % 4))) &&& 281474976710655
def expand : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,v => ((64+(v &&& 3)) <<< (7*((v >>> 2) &&& 63))) ||| expand k (v >>> 8)
def priceRowG0 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x0 else (if i < 2 then 0x42 else 0x108000)) else (if i < 4 then 0x41 else (if i < 5 then 0x2000 else 0x40))) else (if i < 9 then (if i < 7 then 0x104000 else (if i < 8 then 0x20000000000 else 0x43)) else (if i < 10 then (expand 1 0x30) else (if i < 11 then 0x10c000 else 0x2080)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x8200000 else (if i < 14 then 0x20800000000 else 0x410000000)) else (if i < 16 then (expand 1 0x39) else (if i < 17 then (expand 1 0x77) else 0x8000000))) else (if i < 21 then (if i < 19 then (expand 1 0x8c) else (if i < 20 then (expand 1 0x46) else 0x4100000000000000)) else (if i < 22 then (expand 1 0x52) else (if i < 23 then (expand 1 0x9a) else 0x10000000000008200043)))))
def priceRowG1 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (expand 1 0x3e) else (if i < 2 then 0x800000000020c3 else 0x80000000000000)) else (if i < 4 then (expand 1 0x31) else (if i < 5 then (expand 2 0x6106) else (expand 1 0x73)))) else (if i < 9 then (if i < 7 then (expand 14 (packWord 0x9c644c4234 0x24201c18100c0a0402)) else (if i < 8 then 0x100042 else 0x10000000000000000000)) else (if i < 10 then (expand 2 0x4a25) else (if i < 11 then (expand 1 0x66) else (expand 1 0x4a))))) else (if i < 18 then (if i < 15 then (if i < 13 then (expand 2 0x6004) else (if i < 14 then 0x100000 else (expand 9 0x9d65351d110c0b0503))) else (if i < 16 then (expand 7 0x65251d0d0b0403) else (if i < 17 then 0x82000000000000 else (packWord 0x2080000 0x410002080)))) else (if i < 21 then (if i < 19 then 0x208000000008000043 else (if i < 20 then 0x400000000 else (expand 4 0x9d0d0503))) else (if i < 22 then (expand 11 (packWord 0x9d65 0x3525211d110d0a0503)) else (if i < 23 then 0x820000080020c2 else (expand 4 0x651d0d03))))))
def priceRowG2 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (expand 1 0x76) else (if i < 2 then (expand 1 0x8b) else 0x81000400000000)) else (if i < 4 then 0x4200000000000000 else (if i < 5 then (expand 1 0x5e) else (packWord 0x820 0x0)))) else (if i < 9 then (if i < 7 then (expand 1 0x3f) else (if i < 8 then (expand 3 0x9e660a) else (expand 3 0x5f1d06))) else (if i < 10 then (expand 3 0x733915) else (if i < 11 then (expand 4 0x60310503) else 0x100040)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x410108000 else (if i < 14 then (expand 1 0x49) else (packWord 0x41000 0x20800002143))) else (if i < 16 then (expand 4 0x8d432d0b) else (if i < 17 then 0x1000000000000 else (expand 4 0x54280c02)))) else (if i < 21 then (if i < 19 then 0x20000000042 else (if i < 20 then (expand 2 0x3814) else 0x4100000008202080)) else (if i < 22 then (packWord 0x40800 0x20c2) else (if i < 23 then (expand 6 0x9e664d43250b) else (expand 6 0x9e6626190b05))))))
def priceRowG3 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (expand 12 (packWord 0x9d654c 0x3524201d190d0b0503)) else (if i < 2 then (expand 1 0x5a) else 0x4300000430000000)) else (if i < 4 then (packWord (packWord (packWord (packWord 0x4000000 0x8200041830400000) 0x20c183020c1830604) 0x183060c183020c1830) 0x2080830604181060c1) else (if i < 5 then (packWord (packWord (packWord 0x8304041830004000 0x20408104041010004) 0x183060c18302040010) 0x204081020c083060c1) else (packWord (packWord (packWord 0x100041800004100 0x208083060c083060c) 0x183060c18304040810) 0x60c183060008306041)))) else (if i < 9 then (if i < 7 then (packWord (packWord (packWord (packWord 0x2080000004100000 0x8104041830404000) 0x20c1810204083060c) 0x181060c18306041830) 0x604081020c08106041) else (if i < 8 then (expand 33 (packWord (packWord (packWord 0xc5b09d998d89 0x81756d6965615c5451) 0x4d48453c3935312c29) 0x25211d15110d080501)) else (packWord (packWord (packWord (packWord 0x2080000004000000 0x100040820004100) 0x20418304040810204) 0x830204081060c0810) 0x4183020c181020c0))) else (if i < 10 then (packWord (packWord (packWord (packWord 0x2080000000000000 0x8304041830404100) 0x20c183060c1010404) 0x183060c183060c1010) 0x60c183060c183060c1) else (if i < 11 then (packWord (packWord (packWord 0x8304041800004000 0x208081020c183060c) 0x1810608082020c1830) 0x6040830608083060c1) else (packWord (packWord (packWord (packWord 0x4100000 0x8200000830404100) 0x4183060c183060c) 0x183060c18302041830) 0x608081060408306041))))) else (if i < 18 then (if i < 15 then (if i < 13 then (expand 9 0x755938282515110a02) else (if i < 14 then (expand 2 0x7639) else (expand 5 0x7430280800))) else (if i < 16 then (expand 7 0x76663e39140a02) else (if i < 17 then (expand 8 0x7559393025210a02) else (expand 19 (packWord (packWord 0x99 0x81766d6965605e5a4d) 0x3e25211d190d0a0402))))) else (if i < 21 then (if i < 19 then (expand 2 0x9909) else (if i < 20 then (expand 12 (packWord 0x98928c 0x60423e302c140a0402)) else (expand 3 0x993d05))) else (if i < 22 then (expand 12 (packWord 0x92604c 0x42302c2420140a0402)) else (if i < 23 then (packWord (packWord (packWord (packWord 0x2000000004000000 0x104000810404100) 0x21418306141850a14) 0x2830a10085060c1830) 0xa0c1010a0c1850a0c2) else (expand 14 (packWord 0x98928c6046 0x42342c1c14100a0402)))))))
def priceRowG4 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (packWord 0x8504000820 0x8202000010a042) else (if i < 2 then (expand 21 (packWord (packWord 0x9d8a76 0x726d6865615e5a4d3e) 0x35251d19110c0a0502)) else (expand 10 0x926854423828140c0a02))) else (if i < 4 then (expand 13 (packWord 0x92544c4a 0x4238282420140c0a02)) else (if i < 5 then (expand 2 0x490d) else (expand 10 0x926854341c100c0a0402)))) else (if i < 9 then (if i < 7 then (packWord (packWord (packWord (packWord 0x2000000004100000 0x8504000850804100) 0x20c20106142850a0c) 0x2010a10085020c2850) 0x6141830a041830a0c2) else (if i < 8 then (expand 18 (packWord 0x9d8980756c69594d34 0x24201c18100d0a0502)) else (expand 3 0x753909))) else (if i < 10 then (packWord (packWord 0x10000 0x2040010) 0x204081000400108042) else (if i < 11 then (packWord (packWord (packWord (packWord 0x2080000004200000 0x8508042850404100) 0x20c1820000083060c) 0x2850a14285060c1830) 0x60c18306141850a142) else (packWord (packWord 0x10000 0x80000420002040010) 0x204081000400108042))))) else (if i < 18 then (if i < 15 then (if i < 13 then (expand 13 (packWord 0x80756c59 0x524d352924201d0a02)) else (if i < 14 then (packWord (packWord 0x10000 0x420002040000) 0x20408102040010a042) else (expand 10 0x593834251c19100a0502))) else (if i < 16 then (expand 19 (packWord (packWord 0x9d 0x9a8a817265423e3a35) 0x25211d19110d0a0502)) else (if i < 17 then (expand 17 (packWord 0x9d806c68655e5a4c 0x4a3524201d0d0a0502)) else (expand 13 (packWord 0x9d81655e 0x34251c19100d0a0402))))) else (if i < 21 then (if i < 19 then (packWord (packWord (packWord 0x108000820004100 0x2141830614201060c) 0x283061418202142830) 0xa0c184021008506142) else (if i < 20 then 0x102042 else (expand 23 (packWord (packWord 0x9e918a8266 0x625d5249463d393532) 0x2d1d1915110e090502)))) else (if i < 22 then (expand 2 0x7601) else (if i < 23 then (expand 5 0x72513e3115) else (expand 3 0x451502))))))
def priceRowG5 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (expand 24 (packWord (packWord 0x9d98918d8982 0x756e60514e49453d30) 0x2c291e19150d090501)) else (if i < 2 then (expand 21 (packWord (packWord 0x8e7569 0x54514945413d393631) 0x28251e15120c090601)) else (packWord (packWord (packWord 0x840000000 0x20008202080010004) 0x185060c183060c0010) 0x4183021410106141))) else (if i < 4 then (expand 5 0x8975593002) else (if i < 5 then (expand 8 0x7559392825161202) else (expand 15 (packWord 0x756d6561594e 0x4235211d18110d0602))))) else (if i < 9 then (if i < 7 then (expand 18 (packWord 0x9275665d595552423a 0x36312d292219120a02)) else (if i < 8 then (expand 2 0x5902) else (expand 4 0x59191102))) else (if i < 10 then (expand 29 (packWord (packWord (packWord 0xc691 0x8e81756d69605d5951) 0x4d4945413d3a353129) 0x211d1816110c090501)) else (if i < 11 then (expand 17 (packWord 0x99918e8275595141 0x3d3a36312219120901)) else (expand 4 0x9e762511))))) else (if i < 18 then (if i < 15 then (if i < 13 then (expand 3 0x662512) else (if i < 14 then (expand 3 0x4c201a) else 0x4100000410000000)) else (if i < 16 then (expand 3 0x553a0a) else (if i < 17 then 0x10204000000000000000 else (expand 3 0x55390a)))) else (if i < 21 then (if i < 19 then (expand 5 0x7538211511) else (if i < 20 then (expand 3 0x763916) else 0x20c100000000000000)) else (if i < 22 then (expand 4 0x9e8a6622) else (if i < 23 then (expand 3 0x8a3e2d) else (packWord 0x40000 0x204000000000000000))))))
def priceRowG6 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (expand 2 0x765a) else (if i < 2 then (expand 2 0x3e2d) else (expand 7 0x715a3931252111))) else (if i < 4 then (expand 8 0x82665e3622120b03) else (if i < 5 then (expand 2 0x665a) else 0x4001000000002000))) else (if i < 9 then (if i < 7 then (expand 2 0x6619) else (if i < 8 then (expand 4 0x54380a02) else (expand 6 0x9892423e2c02))) else (if i < 10 then (expand 4 0x64201002) else (if i < 11 then (expand 10 0x76735c54483c3b2c0802) else (expand 2 0x5d0a))))) else (if i < 18 then (if i < 15 then (if i < 13 then (expand 2 0x9e8b) else (if i < 14 then 0x20c100000410108000 else (expand 12 (packWord 0x9e815e 0x3a3525211d110b0603)))) else (if i < 16 then (expand 5 0x6c5a352420) else (if i < 17 then 0x81040400000000 else (expand 4 0x5d552d0a)))) else (if i < 21 then (if i < 19 then (expand 9 0x8e81765e362e292102) else (if i < 20 then (expand 11 (packWord 0x8a82 0x725e52393531161103)) else (expand 11 (packWord 0x615a 0x3e251e19120c0a0602)))) else (if i < 22 then (expand 13 (packWord 0x9d998a60 0x5a4e221e190d0a0502)) else (if i < 23 then (expand 8 0x8242362219120a02) else (expand 3 0x5a2102))))))
def priceRowG7 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x1040410000042 else (if i < 2 then (expand 4 0x42180c02) else (expand 7 0x9e8a76552d1502))) else (if i < 4 then (expand 2 0x4925) else (if i < 5 then (expand 6 0x755546390a02) else (expand 3 0x420c02)))) else (if i < 9 then (if i < 7 then (expand 1 0x3d) else (if i < 8 then (expand 8 0x9e998a463e2d0a02) else (expand 3 0x9e2d02))) else (if i < 10 then (expand 3 0x922c02) else (if i < 11 then (expand 3 0x8a4a39) else (expand 2 0x9914))))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x8002000 else (if i < 14 then (expand 3 0x761a03) else (expand 6 0x5529140d0b03))) else (if i < 16 then (packWord 0x40000 0x20c3) else (if i < 17 then (expand 4 0x9e9a5b03) else (expand 1 0x9e)))) else (if i < 21 then (if i < 19 then (expand 9 0x8d613f312d140b0503) else (if i < 20 then 0x4001000400000042 else (expand 1 0x51))) else (if i < 22 then (expand 7 0x9852302c140403) else (if i < 23 then (expand 2 0x8236) else (expand 2 0x684a))))))
def priceRowG8 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (expand 16 (packWord 0xc59e9a81663935 0x211d1a15110d0b0503)) else (if i < 2 then (packWord 0x2041000 0x204080020c0010e043) else (expand 9 0x99342d1c15100b0403))) else (if i < 4 then (expand 2 0x660a) else (if i < 5 then (expand 2 0x663e) else (expand 16 (packWord 0xc5b18d8a726966 0x4d35252115110b0503))))) else (if i < 9 then (if i < 7 then (expand 8 0x68553929150c0b03) else (if i < 8 then (expand 2 0x390b) else (expand 2 0x6511))) else (if i < 10 then (expand 2 0x993f) else (if i < 11 then (expand 9 0x998d3f312d150b0403) else (expand 7 0x8a724a3e2d0a03))))) else (if i < 18 then (if i < 15 then (if i < 13 then (expand 4 0x8d8a3e02) else (if i < 14 then (expand 7 0x8a463f39351511) else (expand 2 0x8c30))) else (if i < 16 then (expand 7 0x552925140d0b03) else (if i < 17 then (expand 3 0x8c0402) else (expand 3 0x8c0c02)))) else (if i < 21 then (if i < 19 then (packWord 0x40010 0x60808200000010c043) else (if i < 20 then (expand 3 0x8c3b17) else (packWord 0x80000000002041010 0x60408000040010c043))) else (if i < 22 then (expand 5 0xc49a8e3915) else (if i < 23 then (expand 1 0xb0) else (packWord (packWord 0x208 0x810c0000104000010) 0x60400002080810c043))))))
def priceRowG9 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (expand 2 0x5e43) else (if i < 2 then (expand 1 0x65) else (expand 6 0x4d4331291d03))) else (if i < 4 then (expand 2 0x6005) else (if i < 5 then (packWord 0x430000000010 0x4000010210000020c3) else (expand 11 (packWord 0x9993 0x8c613f312d150b0503))))) else (if i < 9 then (if i < 7 then (expand 3 0x8c2802) else (if i < 8 then (expand 3 0x750a02) else (packWord 0x820000000020c1010 0x60c18304041010c043))) else (if i < 10 then 0x104043 else (if i < 11 then (expand 6 0x76735a23130a) else (expand 1 0xc5))))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x1040410000000 else (if i < 14 then (expand 4 0x6939150e) else (expand 8 0x69543929150d0a03))) else (if i < 16 then (expand 4 0x6955430b) else (if i < 17 then (expand 4 0x9355150b) else (expand 8 0x93685529150d0b03)))) else (if i < 21 then (if i < 19 then (expand 4 0x43380c02) else (if i < 20 then (expand 8 0x69553829140d0b03) else (expand 4 0x72382814))) else (if i < 22 then (expand 3 0x463525) else (if i < 23 then (expand 3 0x55290e) else (expand 2 0x7202))))))
def priceRowG10 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (expand 8 0x54351d110d0a0503) else (if i < 2 then (expand 1 0x68) else 0x10208000020800000043)) else (if i < 4 then (expand 10 0x998d613e312c150a0503) else (if i < 5 then (expand 4 0x932d0b05) else (expand 9 0x8d613f312d140b0403)))) else (if i < 9 then (if i < 7 then 0x10400000020808200043 else (if i < 8 then 0x10400000000008000043 else (expand 5 0x9a7639150a))) else (if i < 10 then (expand 6 0x9a7655390a03) else (if i < 11 then (expand 7 0x9a8e4a4621150b) else (expand 1 0x58))))) else (if i < 18 then (if i < 15 then (if i < 13 then (packWord 0x800 0x420000042) else (if i < 14 then (expand 2 0x7322) else (expand 3 0x543802))) else (if i < 16 then 0x20808200043 else (if i < 17 then 0x8000043 else (packWord (packWord 0x200 0x82000000104000010) 0x60c100020808308043)))) else (if i < 21 then (if i < 19 then (expand 5 0x935526150b) else (if i < 20 then (expand 6 0x725e46420a03) else (expand 4 0x73544a22))) else (if i < 22 then (expand 11 (packWord 0x934d 0x4b39292521150d0b03)) else (if i < 23 then (packWord (packWord 0x208 0x830c0000100000010) 0x60800002000830c043) else (expand 1 0x69))))))
def priceRowG11 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (expand 4 0x541d0502) else (if i < 2 then 0x10000082000000000000 else 0x8002080)) else (if i < 4 then (packWord 0x20c1000 0x8202041010e0c3) else (if i < 5 then (expand 1 0x38) else 0x20008000042))) else (if i < 9 then (if i < 7 then (expand 9 0x61352d1d14110b0503) else (if i < 8 then (expand 3 0x8c3814) else 0x100000820208000020c2)) else (if i < 10 then (packWord 0x40800 0x820000000020c2) else (if i < 11 then (packWord 0x2080000 0x20c183060c1010e0c3) else (packWord 0x21000102040010 0x4081000400000043))))) else (if i < 18 then (if i < 15 then (if i < 13 then (expand 11 (packWord 0x9993 0x8c61352d1d150b0503)) else (if i < 14 then (packWord 0x820 0x108043) else (packWord 0x40000 0x20808202000010e043))) else (if i < 16 then (expand 2 0x590a) else (if i < 17 then (packWord 0x820 0x82000000002100) else (expand 3 0x991405)))) else (if i < 21 then (if i < 19 then (expand 2 0x720a) else (if i < 20 then (expand 1 0x54) else (expand 4 0x7225210a))) else (if i < 22 then (expand 5 0x767323130a) else (if i < 23 then (expand 2 0x380b) else (expand 2 0x522c))))))
def priceRowG12 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x82000410000000 else (if i < 2 then (expand 1 0x32) else (expand 1 0xc4))) else (if i < 4 then (packWord 0x800 0x0) else (if i < 5 then 0x4101040000000000 else (expand 3 0x770903)))) else (if i < 9 then (if i < 7 then (expand 2 0xc417) else (if i < 8 then (expand 3 0x392915) else (expand 2 0x3916))) else (if i < 10 then 0x10000000020800000000 else (if i < 11 then 0x10404182000410000000 else (expand 3 0x99933f))))) else (if i < 18 then (if i < 15 then (if i < 13 then (expand 3 0xc43814) else (if i < 14 then (packWord 0x20c1010 0x60c182000410108043) else (expand 2 0x3b17))) else (if i < 16 then 0x420000000 else (if i < 17 then (expand 1 0x6c) else (packWord 0x40000 0x2143)))) else (if i < 21 then (if i < 19 then (packWord 0x820000000020c1010 0x20808200041010c043) else (if i < 20 then 0x21000104000010c000 else (packWord 0x82000000002041010 0x60808104040010c043))) else (if i < 22 then (packWord 0x20c1000 0x20c182020c1010a0c3) else (if i < 23 then (expand 4 0x5943250b) else (expand 12 (packWord 0x6c5935 0x3124201d19150b0503)))))))
def priceRowG13 (i : Nat) : Nat := (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (expand 4 0x46221812) else (if i < 2 then (packWord 0x40000 0x82000000002143) else 0x82000000000042)) else (if i < 4 then 0x208000000000000000 else (if i < 5 then 0x80000400000000 else (expand 10 0x9d6534251c100d0b0403)))) else (if i < 9 then (if i < 7 then 0x10208000000000000043 else (if i < 8 then (packWord 0x40010 0x400084000000000043) else (expand 2 0x5a1e))) else (if i < 10 then (expand 5 0x4d30281d02) else (if i < 11 then (packWord 0x40010 0x4000000208000020c3) else (expand 2 0x5a05))))) else (if i < 18 then (if i < 15 then (if i < 13 then (expand 4 0x5925210a) else (if i < 14 then (expand 10 0x614d312c2521150a0503) else (expand 3 0x932521))) else (if i < 16 then (expand 11 (packWord 0x9961 0x47352c1d15110a0503)) else (if i < 17 then (expand 12 (packWord 0x99938d 0x6147351d15110b0503)) else (expand 1 0x8d)))) else (if i < 21 then (if i < 19 then 0x1040000000000 else (if i < 20 then 0x4001040000000000 else (expand 13 (packWord 0x9d654d35 0x25211d19110d0b0503)))) else (if i < 22 then (expand 11 (packWord 0x9d65 0x4d34251c100d0b0403)) else (if i < 23 then (expand 12 (packWord 0x9d6535 0x25211d19110d0b0503)) else (expand 2 0x7303))))))
def priceRowG14 (i : Nat) : Nat := (if i < 5 then (if i < 2 then (if i < 1 then 0x4300000000000000 else (expand 1 0x55)) else (if i < 3 then (expand 3 0x554b22) else (if i < 4 then (expand 2 0x4b23) else (expand 1 0x4b)))) else (if i < 7 then (if i < 6 then (expand 3 0x4b3b23) else (packWord 0x820 0x420000043)) else (if i < 8 then 0x430000043 else (if i < 9 then (expand 2 0x770b) else 0x430000000))))
def priceRow (i : Nat) : Nat := match i/24 with
  | 0 => priceRowG0 (i % 24)
  | 1 => priceRowG1 (i % 24)
  | 2 => priceRowG2 (i % 24)
  | 3 => priceRowG3 (i % 24)
  | 4 => priceRowG4 (i % 24)
  | 5 => priceRowG5 (i % 24)
  | 6 => priceRowG6 (i % 24)
  | 7 => priceRowG7 (i % 24)
  | 8 => priceRowG8 (i % 24)
  | 9 => priceRowG9 (i % 24)
  | 10 => priceRowG10 (i % 24)
  | 11 => priceRowG11 (i % 24)
  | 12 => priceRowG12 (i % 24)
  | 13 => priceRowG13 (i % 24)
  | 14 => priceRowG14 (i % 24)
  | _ => 0
def recipeOffsetBlock (i : Nat) : Nat :=
  (if i < 7 then (if i < 3 then (if i < 1 then (packWord 0x302828080004c3c00 0x40401202070100408) else (if i < 2 then (packWord 0x10080431040ac0c06 0x1038181005030301d) else (packWord 0x33940043200018ca63 0x12050005f02060082a))) else (if i < 5 then (if i < 4 then (packWord 0x4048145a050188c73 0x3008280c010100469) else (packWord 0x221c0c0441808fa02 0x11e4ee06120180418)) else (if i < 6 then (packWord 0x4008082421008040e 0x190280c91100591604) else (packWord 0x20204432010304810 0x10485406000600416)))) else (if i < 11 then (if i < 9 then (if i < 8 then (packWord 0x30100404260181006 0x212bc8c02548780c95) else (packWord 0x40c82014072d40408 0x30081432160185002)) else (if i < 10 then (packWord 0x5c8080c0a0e0300428 0x60508c0a1c068000e) else (packWord 0x101824c10d0084814 0x10400416070308c10))) else (if i < 13 then (if i < 12 then (packWord 0x1009e218011a00404 0x2b37da2080733c7804) else (packWord 0x14018d0060110838ff 0x1a030342e02051ea02)) else (if i < 14 then (packWord 0x7008340686870301a 0x20188905410920600) else (packWord 0xe020100004 0x1743c080e010f8bc02)))))
def recipeOffset (i : Nat) := (recipeOffsetBlock (i/16) >>> (9*(i % 16))) &&& 511
def recipeSlotBlock (i : Nat) : Nat :=
  (if i < 27 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then (packWord (packWord (packWord 0x48202 0xc40190836036200240) 0x80030006000a00100) 0x2c10144046809502b9) else (if i < 2 then (packWord (packWord (packWord 0x24409 0x800028a5002400880) 0x401bd004006bc00c0) 0x20036402699170032) else (packWord (packWord (packWord 0x402a00 0x590012000080340) 0x1c0000136e006995e8) 0x11a0030008882311bd))) else (if i < 4 then (packWord (packWord (packWord 0x36200 0x80010035484b40) 0x10802800206ad40000) 0x8501a00400100008) else (if i < 5 then (packWord (packWord (packWord 0x15403 0x8014002a0034c4940) 0xd201d356a00800550) 0x11a028408c88db8010) else (packWord (packWord (packWord 0x3200 0x8800412b500102ad54) 0x128032003000a00080) 0x9af003000c800c0020)))) else (if i < 9 then (if i < 7 then (packWord (packWord (packWord 0x6420 0x7801d0030024406880) 0x1ac502342adc00c0) 0xa1047484d40d902b1) else (if i < 8 then (packWord (packWord (packWord 0x15402 0x68d5a8010701a00a01) 0x1b803000300080c230) 0x30614a0ac409881ba) else (packWord (packWord (packWord 0x3000 0x1d17012a546a04e88) 0xe8122001404a800c0) 0x2800600688c4ab1ad))) else (if i < 11 then (if i < 10 then (packWord (packWord (packWord 0x2000 0x81ab500008af40) 0x140008537a00200000) 0x22a034406c80000122) else (packWord (packWord (packWord 0x25400 0xa80d1312d000026d44) 0xd7892f000000000990) 0x437a0000c928000)) else (if i < 12 then (packWord (packWord (packWord 0x405aa4 0x940140000000000000) 0x214a000000d3) 0x81500140308018003a) else (packWord (packWord (packWord 0x34200 0xa80950022023400000) 0x95281d015400800000) 0x1b2006006880000008))))) else (if i < 20 then (if i < 16 then (if i < 14 then (packWord (packWord (packWord 0x25484 0xf40000028026402e80) 0xe08000015404880040) 0x8203a00c000031bd) else (if i < 15 then (packWord (packWord (packWord 0x1006 0xa815a8022000000000) 0x148137004006880000) 0x3a000000000140091) else (packWord (packWord (packWord 0x8 0xf40088010017400208) 0xda8000314a006001c0) 0x127000006a80080000))) else (if i < 18 then (if i < 17 then (packWord (packWord 0x800142815000002c80 0x150008000000000090) 0x11a401a21180190008) else (packWord (packWord (packWord 0x3404 0x84d5e8000003400280) 0x9d0000034202840189) 0x826023400400140028)) else (if i < 19 then (packWord (packWord (packWord 0x35400 0x29cda813100000468c) 0x68092002400a049a8) 0x2a000002a80910000) else (packWord (packWord (packWord 0x2000 0xa0000302d207c01000) 0x50000000008c8c9a8) 0x2a000000884130032)))) else (if i < 23 then (if i < 21 then (packWord (packWord (packWord 0x612a00 0xa00000131103a02680) 0x148000005002e80608) 0x9001006a8019201d) else (if i < 22 then (packWord (packWord (packWord 0x256a00 0x40ea2b5016aead40) 0xda80b200000ac80000) 0x11a0060000005cb13d) else (packWord (packWord (packWord 0x3000 0x10523a00400) 0x5500280030068801c0) 0x8534c0040008009a))) else (if i < 25 then (if i < 24 then (packWord (packWord (packWord 0x124a00 0xd10018002106b80) 0x988020006000600041) 0x2b5015400000150122) else (packWord (packWord (packWord 0x58400 0x1492809a003402a80) 0xd1093d003007081628) 0x1b2016400000000927)) else (if i < 26 then (packWord (packWord (packWord 0x36400 0x108f200d000000000) 0x14400000183) 0x1d001000400000132) else (packWord (packWord (packWord 0x5000 0x8000c0092001004c40) 0x48e80b400c0) 0x22a316a04a800c01b2)))))) else (if i < 40 then (if i < 33 then (if i < 30 then (if i < 28 then (packWord (packWord (packWord 0x4000 0x100000000000280) 0x431ad604a00a800c8) 0x30035408c40000122) else (if i < 29 then (packWord (packWord (packWord 0x246e84 0xd40100000000000000) 0x2b10000a4d400d0) 0x2800620040018000a) else (packWord (packWord (packWord 0x435a00 0x55100d047400818) 0x6a0b5012401080083) 0x15004400000000019))) else (if i < 31 then (packWord (packWord (packWord 0x601a48 0xd58528092000042d40) 0xc0000000000400d10) 0x8001000b1) else (if i < 32 then (packWord (packWord (packWord 0x1004 0xe80000000003402a50) 0xe8028038400c000c0) 0x9015408c4004381d) else (packWord (packWord (packWord 0x174a0 0x740100022002400001) 0x150012234ea11801d0) 0x1000000000c9e81a2)))) else (if i < 36 then (if i < 34 then (packWord (packWord (packWord 0x3004 0x8800001a2000000880) 0x120010002549ab) 0x926026400000110000) else (if i < 35 then (packWord (packWord 0x40008000803840af4c 0x718b5007000600040) 0x28028200600d10129) else (packWord (packWord (packWord 0x135a02 0xc8011293d000000010) 0x9a8000003400000490) 0x92002400400090020))) else (if i < 38 then (if i < 37 then (packWord (packWord (packWord 0x5000 0xc000000aa024400400) 0xd10000045400000180) 0x2000302ad40000010) else (packWord (packWord (packWord 0x3000 0x8000821b5004000600) 0xde80200000a2544130) 0xa2d40d52095)) else (if i < 39 then (packWord (packWord (packWord 0x1000 0x40000280d000002880) 0x510018000004880000) 0xc809d01a9) else (packWord (packWord 0x8000c0122005000600 0x9000a0144000055a8) 0x4000000948029))))) else (if i < 47 then (if i < 43 then (if i < 41 then (packWord (packWord (packWord 0x37400 0x200008000000a00) 0x1000ba426a04c8c0a8) 0x18006001000040000) else (if i < 42 then (packWord (packWord 0x4d7a016002000841 0x1918a5536a04c80000) 0x880000018) else (packWord (packWord (packWord 0x5002 0x88000211d000000600) 0x550010026400000550) 0x6004d38b5))) else (if i < 45 then (if i < 44 then (packWord (packWord (packWord 0x4 0xc800801b2003000600) 0x28201a02480000) 0xab50000c4740000038) else (packWord (packWord (packWord 0x456a02 0xfc00c0815001004880) 0x140012014480d851a8) 0x26400000040139)) else (if i < 46 then (packWord (packWord (packWord 0x3000 0x88059201e005000000) 0x402b1006404840000) 0x1420582c4b40110031) else (packWord (packWord (packWord 0x734c04 0x641210000456aa4d58) 0x128009037208a81178) 0x9a000080340180000)))) else (if i < 50 then (if i < 48 then (packWord (packWord 0x12002046b49 0x5a8000603a26f40000) 0x10001006a80040122) else (if i < 49 then (packWord (packWord (packWord 0x2 0xc8095001a001000000) 0x1112b6000000200000) 0x11a000004898d28000) else (packWord (packWord (packWord 0x4002 0xa80090000503a0b040) 0x140000000000000490) 0x9bd000000000100018))) else (if i < 52 then (if i < 51 then (packWord (packWord (packWord 0x68 0xd4000091d037226fc0) 0x20000008a80080) 0x21257a00000db8028) else (packWord (packWord (packWord 0x2400 0xc068020027aa4740) 0x9b8239004000400948) 0x132001000000000000)) else (if i < 53 then (packWord (packWord 0x800000000000000800 0x1c002a046400a08db8) 0x1a9004064d455eb02d) else 0x647a00800550008))))))
def recipeSlot (i : Nat) := (recipeSlotBlock (i/16) >>> (15*(i % 16))) &&& 32767
def locations : Nat → List Nat
  | 0 => [2, 0, 4, 174, 178, 172]
  | 1 => [20, 8, 18, 192, 179, 151]
  | 2 => [10, 6, 8, 174, 192, 157]
  | 3 => [14, 2, 16, 173, 162, 178]
  | 4 => [6, 4, 10, 178, 189, 154]
  | 5 => [12, 0, 16, 173, 201, 151]
  | 6 => [4, 2, 6, 173, 154, 179]
  | 7 => [16, 10, 14, 178, 162, 157]
  | 8 => [20, 0, 18, 172, 189, 151]
  | 9 => [0, 2, 8, 178, 174, 172]
  | 10 => [2, 14, 16, 201, 157, 179]
  | 11 => [4, 12, 14, 201, 178, 151]
  | 12 => [10, 14, 16, 201, 173, 158]
  | 13 => [8, 0, 10, 172, 192, 151]
  | 14 => [12, 8, 14, 192, 201, 151]
  | 15 => [8, 10, 18, 189, 151, 178]
  | _ => []
def mix (v : Nat) : Nat :=
  let x := ((v ^^^ (v >>> 16)) * 2246822519) &&& 4294967295
  ((x ^^^ (x >>> 13)) * 3266489917) &&& 4294967295
def pos (g h slots : Nat) := if g % 2=1 then g/2 else mix (h ^^^ (g/2))%slots
def key (w : Nat) : Nat :=
  let h := w % 1000000007
  slots (pos (offset (h % 801)) h 2884)
def costs (w : Nat) := priceRow (key w / 1828)
def grades (w : Nat) := gradeRow (key w % 1828)
def receipt (r v : Nat) :=
  let h := (v % 1000000007+r*2654435761)%4294967291
  recipeSlot (pos (recipeOffset (h % 237)) h 852)
def lowest (m : Nat) := (m ^^^ (m &&& (m-1))).log2
def gradeSelect : List Nat → Nat → Nat → Nat → Nat
  | [],_,_,c => if c=0 then 16 else lowest c
  | w::ws,a,b,c =>
    let v := grades w
    let z := v &&& 65535
    let one := (v >>> 16) &&& 65535
    let c' := (c &&& z) ||| (b &&& one) ||| (a &&& (v >>> 32))
    if c'=0 then 16 else gradeSelect ws (a &&& z) ((b &&& z) ||| (a &&& one)) c'
def weightGuard (cap : Nat) (ws : List Nat) : Bool :=
  if cap+1=ws.length then
    let i := gradeSelect ws 65535 65535 65535
    if i<16 then SixWeight.test (locations i) cap ws else false
  else false
def spread : Nat := (packWord (packWord (packWord (packWord (packWord (packWord 0x204 0x81020408102040810) 0x204081020408102040) 0x810204081020408102) 0x40810204081020408) 0x102040810204081020) 0x408102040810204081)
def thresholds : Nat := (packWord (packWord (packWord (packWord (packWord (packWord 0xa14 0x2850a142860c183060) 0x810204081020408102) 0x4142428b102830708) 0x1c48a0e1c507122438) 0xb102858b141c3870e1) 0xc3870e1c3870e2838b)
def chargePick : List Nat → Nat → Nat → Nat
  | [], common, left =>
    let hits := common &&& left
    if hits=0 then 64 else lowest hits / 7
  | w::ws,common,left =>
    let v := costs w
    let still := common &&& v
    if still=0 then 64 else chargePick ws still (left-(v &&& (spread*3)))
def which (cap : Nat) (ws : List Nat) := chargePick ws (spread*64) (thresholds+spread*(63+ws.length-cap))
def ruleFor : Nat → Option Rule
  | 0 => some SixRule0.rule
  | 1 => some SixRule1.rule
  | 2 => some SixRule2.rule
  | 3 => some SixRule3.rule
  | 4 => some SixRule4.rule
  | 5 => some SixRule5.rule
  | 6 => some SixRule6.rule
  | 7 => some SixRule7.rule
  | 8 => some SixRule8.rule
  | 9 => some SixRule9.rule
  | 10 => some SixRule10.rule
  | 11 => some SixRule11.rule
  | 12 => some SixRule12.rule
  | 13 => some SixRule13.rule
  | 14 => some SixRule14.rule
  | 15 => some SixRule15.rule
  | 16 => some SixRule16.rule
  | 17 => some SixRule17.rule
  | 18 => some SixRule18.rule
  | 19 => some SixRule19.rule
  | 20 => some SixRule20.rule
  | 21 => some SixRule21.rule
  | 22 => some SixRule22.rule
  | 23 => some SixRule23.rule
  | 24 => some SixRule24.rule
  | 25 => some SixRule25.rule
  | 26 => some SixRule26.rule
  | 27 => some SixRule27.rule
  | 28 => some SixRule28.rule
  | 29 => some SixRule29.rule
  | 32 => some SixRule32.rule
  | 34 => some SixRule34.rule
  | 35 => some SixRule35.rule
  | 36 => some SixRule36.rule
  | 38 => some SixRule38.rule
  | 39 => some SixRule39.rule
  | 44 => some SixRule44.rule
  | 49 => some SixRule49.rule
  | _ => none
def priceGuard (cap : Nat) (ws : List Nat) : Bool :=
  let i := which cap ws
  if i<64 then match ruleFor i with
    | some r => SixReceipt.hit r (receipt i) cap ws
    | none => false
  else false
def guard (cap : Nat) (ws : List Nat) : Bool := weightGuard cap ws || priceGuard cap ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem legal : ∀ i : Fin 16, (locations i.val).all allM.testBit = true := by decide +kernel
theorem weightSound : Safe weightGuard := by
  intro s cap ws small run
  simp only [weightGuard]
  split
  · split
    · rename_i hi
      apply SixWeight.testSafe _ _ small run
      intro x hx
      exact List.all_eq_true.mp (legal ⟨_,hi⟩) x hx
    · rfl
  · rfl
end SixFine
namespace SixPat0
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x18618618618 <<< 256) ||| (0x6186186186186186 <<< 192) ||| (0x18618618618003ff <<< 128) ||| (0xff00000000003fff <<< 64) ||| 0xf00000000003ffff
def x1 : Nat := (0x82082082082 <<< 256) ||| (0x820820820820820 <<< 192) ||| (0x820820820800fc00 <<< 128) ||| (0x3f000000000fc003 <<< 64) ||| 0xf000000000fc003f
def x2 : Nat := (0x20820820820 <<< 256) ||| (0x8208208208208208 <<< 192) ||| (0x208208208200000f <<< 128) ||| (0xc000003f000000fc <<< 64) ||| 0x3f000000fc0
def x3 : Nat := (0x4104104104 <<< 256) ||| (0x1041041041041041 <<< 192) ||| (0x4104104107f03f0 <<< 128) ||| (0xfc003f03f00 <<< 64) ||| 0xfc003f03f000
def x4 : Nat := (0x49249249249 <<< 256) ||| (0x2492492492492492 <<< 192) ||| (0x4924924924800000 <<< 128) ||| (0x3f00000000000 <<< 64) ||| 0x3f000000000000
def x5 : Nat := (0x10410410410 <<< 256) ||| (0x4104104104104104 <<< 192) ||| (0x1041041041000000 <<< 128) ||| (0xfc0000fc000000 <<< 64) ||| 0xfc0000fc0000000
def x6 : Nat := (0x61861861861 <<< 256) ||| (0x8618618618618618 <<< 192) ||| (0x61861861863ffc00 <<< 128) ||| (0xffffc000 <<< 64) ||| 0xffffc0000
def x7 : Nat := (0x82082082082 <<< 256) ||| (0x820820820820820 <<< 192) ||| (0x8208208208000000 <<< 128) ||| (0xffffff00000000 <<< 64) ||| 0xffffff000000000
def x8 : Nat := (0xe38e38e38e3 <<< 256) ||| (0x8e38e38e38e38e38 <<< 192) ||| (0xe38e38e38e3ffc00 <<< 128) ||| (0xffffffffffc000 <<< 64) ||| 0xffffffffffc0000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6, x7, x8]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5, x6, x7]
def ws1 : List Nat := [x0, x1, x2, x3, x4, x5, x6, x7, x8]
def legalRoots : List (List Nat) := [ws0, ws1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 11) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
end SixPat0
namespace SixTier0
open BaseCircuit SixMonotone
def grade (w : Nat) : Nat :=
  let s0 := w.testBit 0
  let s1 := w.testBit 6
  let s2 := w.testBit 12
  let s3 := w.testBit 18
  let s4 := w.testBit 24
  let s5 := w.testBit 30
  let s6 := w.testBit 36
  let s7 := w.testBit 42
  let s8 := w.testBit 48
  let s9 := w.testBit 54
  let s10 := w.testBit 150
  let s11 := w.testBit 151
  let s12 := w.testBit 152
  let s13 := w.testBit 153
  let s14 := w.testBit 154
  let s15 := w.testBit 155
  let v0 := (if s1 then 2049 else 0) ||| (if s4 then 16386 else 0) ||| (if s9 then 32772 else 0) ||| (if s2 then 8 else 0) ||| (if s3 then 528 else 0) ||| (if s7 then 32 else 0) ||| (if s0 then 8256 else 0) ||| (if s6 then 4480 else 0) ||| (if s5 then 1024 else 0)
  let v1 := (if s0 then 657 else 0) ||| (if s3 then 9218 else 0) ||| (if s5 then 4 else 0) ||| (if s1 then 4424 else 0) ||| (if s2 then 49184 else 0) ||| (if s6 then 2048 else 0)
  let v2 := (if s6 then 5 else 0) ||| (if s7 then 32770 else 0) ||| (if s4 then 8 else 0) ||| (if s5 then 24592 else 0) ||| (if s9 then 3104 else 0) ||| (if s3 then 64 else 0) ||| (if s1 then 640 else 0) ||| (if s8 then 4352 else 0)
  let v3 := (if s15 then 3075 else 0) ||| (if s13 then 76 else 0) ||| (if s12 then 16432 else 0) ||| (if s11 then 896 else 0) ||| (if s14 then 12288 else 0) ||| (if s10 then 32768 else 0)
  let v4 := (if s13 then 641 else 0) ||| (if s10 then 10 else 0) ||| (if s15 then 37220 else 0) ||| (if s14 then 16400 else 0) ||| (if s12 then 3072 else 0) ||| (if s11 then 8192 else 0)
  let v5 := (if s12 then 32773 else 0) ||| (if s13 then 6402 else 0) ||| (if s11 then 72 else 0) ||| (if s15 then 8848 else 0) ||| (if s10 then 16416 else 0) ||| (if s14 then 1024 else 0)
  SixGrade.parallelFees v0 v1 v2 v3 v4 v5
def positions : Nat → List Nat
  | 0 => [6, 0, 36, 155, 153, 152]
  | 1 => [24, 18, 42, 155, 150, 153]
  | 2 => [54, 30, 36, 153, 155, 152]
  | 3 => [12, 6, 24, 153, 150, 151]
  | 4 => [18, 0, 30, 152, 154, 155]
  | 5 => [42, 12, 54, 152, 155, 150]
  | 6 => [0, 6, 18, 153, 155, 151]
  | 7 => [36, 0, 6, 151, 153, 155]
  | 8 => [36, 6, 48, 151, 155, 153]
  | 9 => [18, 0, 6, 151, 153, 155]
  | 10 => [30, 18, 54, 155, 152, 154]
  | 11 => [6, 36, 54, 155, 152, 153]
  | 12 => [36, 6, 48, 154, 155, 153]
  | 13 => [0, 18, 30, 154, 151, 155]
  | 14 => [24, 12, 30, 152, 154, 150]
  | 15 => [54, 12, 42, 150, 155, 152]
  | _ => []
def guard := SixGrade.ranked grade positions
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : Safe guard := SixGrade.rankedSafe _ _ (by decide +kernel)
end SixTier0
namespace SixTier0Batch0
open CertPieces
open BaseCircuit SixMonotone Dec01OrderedSplit
def z0 : Nat := SixPat0.x0 ||| SixPat0.x5
def z1 : Nat := SixPat0.x1 ||| SixPat0.x7
def z2 : Nat := SixPat0.x2 ||| SixPat0.x6
def z3 : Nat := SixPat0.x4 &&& SixPat0.x7
def b0 : Branch := ⟨cutNode SixTier0.guard 9 0,kidsBinRoot false 3 SixPat0.ws0⟩
def w1 : List Nat := [z0,SixPat0.x1,SixPat0.x2,SixPat0.x3,SixPat0.x4,SixPat0.x6,SixPat0.x7]
def b1 : Branch := ⟨cutNode SixTier0.guard 8 0,kidsBin false 3 w1⟩
def w2 : List Nat := [z1,SixPat0.x0,SixPat0.x2,SixPat0.x3,SixPat0.x4,SixPat0.x5,SixPat0.x6]
def b2 : Branch := ⟨cutNode SixTier0.guard 8 0,kidsBin false 3 w2⟩
def w3 : List Nat := [z2,SixPat0.x0,SixPat0.x1,SixPat0.x3,SixPat0.x4,SixPat0.x5,SixPat0.x7]
def b3 : Branch := ⟨cutNode SixTier0.guard 8 0,kidsBin false 3 w3⟩
def w4 : List Nat := [z3,SixPat0.x7,SixPat0.x0,SixPat0.x1,SixPat0.x2,SixPat0.x3,SixPat0.x5,SixPat0.x6]
def b4 : Branch := ⟨cutNode SixTier0.guard 8 0,kidsBin false 2 w4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j0 : Piece b0 0 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j4 : Piece b0 4 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j9 : Piece b0 9 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j10 : Piece b0 10 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j13 : Piece b0 13 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j14 : Piece b0 14 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j16 : Piece b0 16 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j28 : Piece b0 28 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j30 : Piece b0 30 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j37 : Piece b0 37 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j40 : Piece b0 40 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j44 : Piece b0 44 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j45 : Piece b0 45 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j46 : Piece b0 46 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j49 : Piece b0 49 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j56 : Piece b0 56 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j59 : Piece b0 59 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j0 : Piece b1 0 20 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j20 : Piece b1 20 9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j29 : Piece b1 29 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j32 : Piece b1 32 10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e1 : Tail b1 42 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1 : Tail b1 0 := (addAt b1 0 20 20 rfl p1j0 (addAt b1 20 9 29 rfl p1j20 (addAt b1 29 3 32 rfl p1j29 (addAt b1 32 10 42 rfl p1j32 e1))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r1 : cutNode SixTier0.guard 9 0 3 w1 = false := fromNode SixTier0.guard 8 9 3 w1 b1 rfl rfl (by decide) a1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j0 : Piece b2 0 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j7 : Piece b2 7 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e2 : Tail b2 13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2 : Tail b2 0 := (addAt b2 0 7 7 rfl p2j0 (addAt b2 7 6 13 rfl p2j7 e2))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r2 : cutNode SixTier0.guard 9 0 3 w2 = false := fromNode SixTier0.guard 8 9 3 w2 b2 rfl rfl (by decide) a2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j0 : Piece b3 0 23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j23 : Piece b3 23 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e3 : Tail b3 27 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3 : Tail b3 0 := (addAt b3 0 23 23 rfl p3j0 (addAt b3 23 4 27 rfl p3j23 e3))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r3 : cutNode SixTier0.guard 9 0 3 w3 = false := fromNode SixTier0.guard 8 9 3 w3 b3 rfl rfl (by decide) a3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j0 : Piece b4 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j24 : Piece b4 24 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j48 : Piece b4 48 16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e4 : Tail b4 64 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a4 : Tail b4 0 := (addAt b4 0 24 24 rfl p4j0 (addAt b4 24 24 48 rfl p4j24 (addAt b4 48 16 64 rfl p4j48 e4)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4 : cutNode SixTier0.guard 9 0 2 w4 = false := fromNode SixTier0.guard 8 9 2 w4 b4 rfl rfl (by decide) a4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j15 : Piece b0 15 1 := select b0 15 3 w1 (by decide +kernel) (viewStep (cutNode SixTier0.guard 9 0) b0.step rfl 3 w1 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j29 : Piece b0 29 1 := select b0 29 3 w2 (by decide +kernel) (viewStep (cutNode SixTier0.guard 9 0) b0.step rfl 3 w2 r2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j39 : Piece b0 39 1 := select b0 39 3 w3 (by decide +kernel) (viewStep (cutNode SixTier0.guard 9 0) b0.step rfl 3 w3 r3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j58 : Piece b0 58 1 := select b0 58 2 w4 (by decide +kernel) (viewStep (cutNode SixTier0.guard 9 0) b0.step rfl 2 w4 r4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e0 : Tail b0 65 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0 : Tail b0 0 := (addAt b0 0 4 4 rfl p0j0 (addAt b0 4 5 9 rfl p0j4 (addAt b0 9 1 10 rfl p0j9 (addAt b0 10 3 13 rfl p0j10 (addAt b0 13 1 14 rfl p0j13 (addAt b0 14 1 15 rfl p0j14 (addAt b0 15 1 16 rfl p0j15 (addAt b0 16 12 28 rfl p0j16 (addAt b0 28 1 29 rfl p0j28 (addAt b0 29 1 30 rfl p0j29 (addAt b0 30 7 37 rfl p0j30 (addAt b0 37 2 39 rfl p0j37 (addAt b0 39 1 40 rfl p0j39 (addAt b0 40 4 44 rfl p0j40 (addAt b0 44 1 45 rfl p0j44 (addAt b0 45 1 46 rfl p0j45 (addAt b0 46 3 49 rfl p0j46 (addAt b0 49 7 56 rfl p0j49 (addAt b0 56 2 58 rfl p0j56 (addAt b0 58 1 59 rfl p0j58 (addAt b0 59 6 65 rfl p0j59 e0)))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : cutRoot SixTier0.guard 9 0 3 SixPat0.ws0 = false := fromRoot SixTier0.guard 9 3 SixPat0.ws0 b0 rfl (by decide) a0
end SixTier0Batch0
namespace SixTier0
open BaseCircuit SixMonotone
theorem no0 : cutRoot guard 9 0 3 SixPat0.ws0 = false := SixTier0Batch0.result
end SixTier0
namespace SixTier0Batch1
open CertPieces
open BaseCircuit SixMonotone Dec01OrderedSplit
def z0 : Nat := SixPat0.x0 ||| SixPat0.x5
def b0 : Branch := ⟨cutNode SixTier0.guard 9 0,kidsBinRoot false 2 SixPat0.ws1⟩
def w1 : List Nat := [z0,SixPat0.x1,SixPat0.x2,SixPat0.x3,SixPat0.x4,SixPat0.x6,SixPat0.x7,SixPat0.x8]
def b1 : Branch := ⟨cutNode SixTier0.guard 8 0,kidsBin false 2 w1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j0 : Piece b0 0 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j12 : Piece b0 12 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j14 : Piece b0 14 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j16 : Piece b0 16 18 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j34 : Piece b0 34 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j42 : Piece b0 42 10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j52 : Piece b0 52 9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j61 : Piece b0 61 9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j70 : Piece b0 70 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j77 : Piece b0 77 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j82 : Piece b0 82 11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j93 : Piece b0 93 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j94 : Piece b0 94 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j95 : Piece b0 95 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j0 : Piece b1 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j24 : Piece b1 24 22 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j46 : Piece b1 46 18 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j64 : Piece b1 64 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e1 : Tail b1 67 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1 : Tail b1 0 := (addAt b1 0 24 24 rfl p1j0 (addAt b1 24 22 46 rfl p1j24 (addAt b1 46 18 64 rfl p1j46 (addAt b1 64 3 67 rfl p1j64 e1))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r1 : cutNode SixTier0.guard 9 0 2 w1 = false := fromNode SixTier0.guard 8 9 2 w1 b1 rfl rfl (by decide) a1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j15 : Piece b0 15 1 := select b0 15 2 w1 (by decide +kernel) (viewStep (cutNode SixTier0.guard 9 0) b0.step rfl 2 w1 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e0 : Tail b0 97 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0 : Tail b0 0 := (addAt b0 0 12 12 rfl p0j0 (addAt b0 12 2 14 rfl p0j12 (addAt b0 14 1 15 rfl p0j14 (addAt b0 15 1 16 rfl p0j15 (addAt b0 16 18 34 rfl p0j16 (addAt b0 34 8 42 rfl p0j34 (addAt b0 42 10 52 rfl p0j42 (addAt b0 52 9 61 rfl p0j52 (addAt b0 61 9 70 rfl p0j61 (addAt b0 70 7 77 rfl p0j70 (addAt b0 77 5 82 rfl p0j77 (addAt b0 82 11 93 rfl p0j82 (addAt b0 93 1 94 rfl p0j93 (addAt b0 94 1 95 rfl p0j94 (addAt b0 95 2 97 rfl p0j95 e0)))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : cutRoot SixTier0.guard 9 0 2 SixPat0.ws1 = false := fromRoot SixTier0.guard 9 2 SixPat0.ws1 b0 rfl (by decide) a0
end SixTier0Batch1
namespace SixTier0
open BaseCircuit SixMonotone
theorem no1 : cutRoot guard 9 0 2 SixPat0.ws1 = false := SixTier0Batch1.result
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ SixPat0.inputs.sublists, (decide (ws.length ≤ 11) && cutFull false ws) = true → cutRoot guard 9 0 (11-ws.length) ws = false := by
  intro ws hw h
  have z := SixPat0.classified ws hw h
  simp only [SixPat0.legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl | rfl
  · exact no0
  · exact no1
end SixTier0
namespace SixSlimRule0
open SixRule0
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 11 := by
  apply monoCutLower SixTier0.guard SixTier0.safe (rs := samples) (inp := SixPat0.inputs) (k := 9)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat0.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixTier0.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 11 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixSlimRule0
namespace SixPat1
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x66666666666 <<< 256) ||| (0x6666666666666666 <<< 192) ||| (0x666666666640f000 <<< 128) ||| (0xf0000f0000f0000 <<< 64) ||| 0xf0000f0000f0000f
def x1 : Nat := (0x55555555555 <<< 256) ||| (0x5555555555555555 <<< 192) ||| (0x55555555554f0000 <<< 128) ||| (0xf0000f0000f0000f <<< 64) ||| 0xf0000f0000f0
def x2 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x8888888888b0f00f <<< 128) ||| (0xf00f0f00f0f00f0 <<< 64) ||| 0xf00f0f00f0f00f0f
def x3 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x88888888888f00f0 <<< 128) ||| (0xf00f0f00f0f00f0f <<< 64) ||| 0xf0f00f0f00f0f0
def x4 : Nat := (0x11111111111 <<< 256) ||| (0x1111111111111111 <<< 192) ||| (0x1111111111300f0f <<< 128) ||| (0xf0f00f0f00f0f0 <<< 64) ||| 0xf0f00f0f00f0f00
def x5 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x2222222222000ff0 <<< 128) ||| (0xff000ff000ff00 <<< 64) ||| 0xff000ff000ff000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 5 0 1 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → guarded_root 5 0 (7-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixPat1
namespace SixRule1
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat1.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat1.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat1.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule1
namespace SixPat2
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x22222222220f0000 <<< 128) ||| (0xf0f000000f0f00 <<< 64) ||| 0xf0f000000f0f
def x1 : Nat := (0x11111111111 <<< 256) ||| (0x1111111111111111 <<< 192) ||| (0x11111111113f0000 <<< 128) ||| (0xf00ff0000f00ff00 <<< 64) ||| 0xf00ff0000f00ff
def x2 : Nat := (0x44444444444 <<< 256) ||| (0x4444444444444444 <<< 192) ||| (0x44444444447000f0 <<< 128) ||| (0xf0f000f00f0f000 <<< 64) ||| 0xf00f0f000f00f0f0
def x3 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x888888888880000f <<< 128) ||| (0xff00000f0ff0000 <<< 64) ||| 0xf0ff00000f0ff00
def x4 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x8888888888800f00 <<< 128) ||| (0xf00000f00f00000f <<< 64) ||| 0xf00000f00f0000
def x5 : Nat := (0x11111111111 <<< 256) ||| (0x1111111111111111 <<< 192) ||| (0x111111111100f00f <<< 128) ||| (0xf00f00000f0 <<< 64) ||| 0xf00000f00f00000
def x6 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x222222222200fff0 <<< 128) ||| (0xfff000000ff <<< 64) ||| 0xf000000fff000000
def x7 : Nat := (0x33333333333 <<< 256) ||| (0x3333333333333333 <<< 192) ||| (0x333333333300ffff <<< 128) ||| (0xffff00000ff <<< 64) ||| 0xff00000ffff00000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6, x7]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws1 : List Nat := [x0, x1, x2, x3, x4, x5, x6, x7]
def legalRoots : List (List Nat) := [ws0, ws1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 10) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
end SixPat2
namespace SixTier2
open BaseCircuit SixMonotone
def grade (w : Nat) : Nat :=
  let s0 := w.testBit 0
  let s1 := w.testBit 4
  let s2 := w.testBit 8
  let s3 := w.testBit 12
  let s4 := w.testBit 16
  let s5 := w.testBit 20
  let s6 := w.testBit 24
  let s7 := w.testBit 28
  let s8 := w.testBit 32
  let s9 := w.testBit 150
  let s10 := w.testBit 151
  let s11 := w.testBit 152
  let s12 := w.testBit 153
  let v0 := (if s0 then 18433 else 0) ||| (if s3 then 2 else 0) ||| (if s8 then 4 else 0) ||| (if s6 then 8 else 0) ||| (if s1 then 16 else 0) ||| (if s2 then 1568 else 0) ||| (if s4 then 4160 else 0) ||| (if s5 then 32896 else 0) ||| (if s7 then 8448 else 0)
  let v1 := (if s2 then 16513 else 0) ||| (if s1 then 2050 else 0) ||| (if s5 then 4 else 0) ||| (if s3 then 8712 else 0) ||| (if s0 then 1136 else 0) ||| (if s4 then 256 else 0) ||| (if s7 then 36864 else 0)
  let v2 := (if s4 then 1025 else 0) ||| (if s5 then 16418 else 0) ||| (if s7 then 76 else 0) ||| (if s6 then 10768 else 0) ||| (if s8 then 37248 else 0)
  let v3 := (if s10 then 16397 else 0) ||| (if s11 then 1314 else 0) ||| (if s12 then 37072 else 0) ||| (if s9 then 10752 else 0)
  let v4 := (if s11 then 53377 else 0) ||| (if s10 then 1122 else 0) ||| (if s12 then 11020 else 0) ||| (if s9 then 16 else 0)
  let v5 := (if s12 then 17441 else 0) ||| (if s9 then 10 else 0) ||| (if s11 then 2132 else 0) ||| (if s10 then 45952 else 0)
  SixGrade.parallelFees v0 v1 v2 v3 v4 v5
def positions : Nat → List Nat
  | 0 => [0, 8, 16, 151, 152, 153]
  | 1 => [12, 4, 20, 152, 151, 150]
  | 2 => [32, 20, 28, 151, 153, 152]
  | 3 => [24, 12, 28, 151, 153, 150]
  | 4 => [4, 0, 24, 153, 150, 152]
  | 5 => [8, 0, 20, 152, 151, 153]
  | 6 => [16, 0, 28, 153, 151, 152]
  | 7 => [20, 8, 32, 153, 152, 151]
  | 8 => [28, 16, 32, 152, 153, 151]
  | 9 => [8, 12, 24, 150, 153, 151]
  | 10 => [8, 0, 16, 152, 151, 153]
  | 11 => [0, 4, 24, 150, 153, 152]
  | 12 => [16, 28, 32, 153, 152, 151]
  | 13 => [28, 12, 24, 150, 153, 151]
  | 14 => [0, 8, 20, 151, 152, 153]
  | 15 => [20, 28, 32, 153, 152, 151]
  | _ => []
def guard := SixGrade.ranked grade positions
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : Safe guard := SixGrade.rankedSafe _ _ (by decide +kernel)
end SixTier2
namespace SixTier2Batch0
open CertPieces
open BaseCircuit SixMonotone Dec01OrderedSplit
def b0 : Branch := ⟨cutNode SixTier2.guard 8 0,kidsBinRoot false 3 SixPat2.ws0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j0 : Piece b0 0 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j12 : Piece b0 12 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j20 : Piece b0 20 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j22 : Piece b0 22 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j24 : Piece b0 24 13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j37 : Piece b0 37 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e0 : Tail b0 45 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0 : Tail b0 0 := (addAt b0 0 12 12 rfl p0j0 (addAt b0 12 8 20 rfl p0j12 (addAt b0 20 2 22 rfl p0j20 (addAt b0 22 2 24 rfl p0j22 (addAt b0 24 13 37 rfl p0j24 (addAt b0 37 8 45 rfl p0j37 e0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : cutRoot SixTier2.guard 8 0 3 SixPat2.ws0 = false := fromRoot SixTier2.guard 8 3 SixPat2.ws0 b0 rfl (by decide) a0
end SixTier2Batch0
namespace SixTier2
open BaseCircuit SixMonotone
theorem no0 : cutRoot guard 8 0 3 SixPat2.ws0 = false := SixTier2Batch0.result
end SixTier2
namespace SixTier2Batch1
open CertPieces
open BaseCircuit SixMonotone Dec01OrderedSplit
def b0 : Branch := ⟨cutNode SixTier2.guard 8 0,kidsBinRoot false 2 SixPat2.ws1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j0 : Piece b0 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j24 : Piece b0 24 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j48 : Piece b0 48 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e0 : Tail b0 72 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0 : Tail b0 0 := (addAt b0 0 24 24 rfl p0j0 (addAt b0 24 24 48 rfl p0j24 (addAt b0 48 24 72 rfl p0j48 e0)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : cutRoot SixTier2.guard 8 0 2 SixPat2.ws1 = false := fromRoot SixTier2.guard 8 2 SixPat2.ws1 b0 rfl (by decide) a0
end SixTier2Batch1
namespace SixTier2
open BaseCircuit SixMonotone
theorem no1 : cutRoot guard 8 0 2 SixPat2.ws1 = false := SixTier2Batch1.result
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ SixPat2.inputs.sublists, (decide (ws.length ≤ 10) && cutFull false ws) = true → cutRoot guard 8 0 (10-ws.length) ws = false := by
  intro ws hw h
  have z := SixPat2.classified ws hw h
  simp only [SixPat2.legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl | rfl
  · exact no0
  · exact no1
end SixTier2
namespace SixSlimRule2
open SixRule2
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 10 := by
  apply monoCutLower SixTier2.guard SixTier2.safe (rs := samples) (inp := SixPat2.inputs) (k := 8)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat2.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixTier2.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 10 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixSlimRule2
namespace SixPat3
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x44444444444 <<< 256) ||| (0x4444444444444444 <<< 192) ||| (0x44444444444ff000 <<< 128) ||| (0xff000ff000ff000f <<< 64) ||| 0xf000ff000ff000ff
def x1 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x222222222230f00f <<< 128) ||| (0xf00f0f00f0f00f0 <<< 64) ||| 0xf00f0f00f0f00f0f
def x2 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x88888888888f00f0 <<< 128) ||| (0xf00f0f00f0f00f0f <<< 64) ||| 0xf0f00f0f00f0f0
def x3 : Nat := (0x55555555555 <<< 256) ||| (0x5555555555555555 <<< 192) ||| (0x5555555555400f00 <<< 128) ||| (0xf0000f0000f000 <<< 64) ||| 0xf0000f0000f0000
def x4 : Nat := (0x99999999999 <<< 256) ||| (0x9999999999999999 <<< 192) ||| (0x9999999999b0000f <<< 128) ||| (0xf0000f0000f0 <<< 64) ||| 0xf0000f0000f00
def x5 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x2222222222000ff0 <<< 128) ||| (0xff000ff000ff00 <<< 64) ||| 0xff000ff000ff000
def x6 : Nat := (0xbbbbbbbbbbb <<< 256) ||| (0xbbbbbbbbbbbbbbbb <<< 192) ||| (0xbbbbbbbbbbb00fff <<< 128) ||| (0xfff00fff00fff0 <<< 64) ||| 0xfff00fff00fff00
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5]
def ws1 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0, ws1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 5 0 1 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no1 : guarded_root 5 0 0 ws1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → guarded_root 5 0 (7-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl | rfl
  · exact no0
  · exact no1
end SixPat3
namespace SixRule3
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat3.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat3.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat3.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule3
namespace SixPat4
open BaseCircuit Dec01Guarded
def x0 : Nat := (0xccccccccccc <<< 256) ||| (0xcccccccccccccccc <<< 192) ||| (0xccccccccccc0f000 <<< 128) ||| (0xf0000f0000f0000 <<< 64) ||| 0xf0000f0000f0000f
def x1 : Nat := (0x11111111111 <<< 256) ||| (0x1111111111111111 <<< 192) ||| (0x111111111130f00f <<< 128) ||| (0xf00f0f00f0f00f0 <<< 64) ||| 0xf00f0f00f0f00f0f
def x2 : Nat := (0x44444444444 <<< 256) ||| (0x4444444444444444 <<< 192) ||| (0x44444444444f00f0 <<< 128) ||| (0xf00f0f00f0f00f0f <<< 64) ||| 0xf0f00f0f00f0f0
def x3 : Nat := (0x99999999999 <<< 256) ||| (0x9999999999999999 <<< 192) ||| (0x99999999998f0f00 <<< 128) ||| (0xf0f00f0f00f0f00f <<< 64) ||| 0xf00f0f00f0f00f0
def x4 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x2222222222300fff <<< 128) ||| (0xfff00fff00fff0 <<< 64) ||| 0xfff00fff00fff00
def inputs : List Nat := [x0, x1, x2, x3, x4]
def ws0 : List Nat := [x0, x1, x2, x3, x4]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 5 0 2 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → guarded_root 5 0 (7-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixPat4
namespace SixRule4
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat4.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat4.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat4.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule4
namespace SixPat5
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x55555555555 <<< 256) ||| (0x5555555555555555 <<< 192) ||| (0x555555555540f000 <<< 128) ||| (0xf0000f0000f0000 <<< 64) ||| 0xf0000f0000f0000f
def x1 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x22222222220ff000 <<< 128) ||| (0xff000ff000ff000f <<< 64) ||| 0xf000ff000ff000ff
def x2 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x8888888888bf000f <<< 128) ||| (0xf000ff000ff000ff <<< 64) ||| 0xff000ff000ff0
def x3 : Nat := (0xccccccccccc <<< 256) ||| (0xcccccccccccccccc <<< 192) ||| (0xccccccccccc000f0 <<< 128) ||| (0xf0000f0000f00 <<< 64) ||| 0xf0000f0000f000
def x4 : Nat := (0x11111111111 <<< 256) ||| (0x1111111111111111 <<< 192) ||| (0x1111111111300f0f <<< 128) ||| (0xf0f00f0f00f0f0 <<< 64) ||| 0xf0f00f0f00f0f00
def x5 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x2222222222000ff0 <<< 128) ||| (0xff000ff000ff00 <<< 64) ||| 0xff000ff000ff000
def x6 : Nat := (0x33333333333 <<< 256) ||| (0x3333333333333333 <<< 192) ||| (0x3333333333300fff <<< 128) ||| (0xfff00fff00fff0 <<< 64) ||| 0xfff00fff00fff00
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5]
def ws1 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0, ws1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 5 0 1 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no1 : guarded_root 5 0 0 ws1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → guarded_root 5 0 (7-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl | rfl
  · exact no0
  · exact no1
end SixPat5
namespace SixRule5
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat5.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat5.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat5.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule5
namespace SixPat6
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x99999999999 <<< 256) ||| (0x9999999999999999 <<< 192) ||| (0x999999999980f000 <<< 128) ||| (0xf0000f0000f0000 <<< 64) ||| 0xf0000f0000f0000f
def x1 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x22222222220ff000 <<< 128) ||| (0xff000ff000ff000f <<< 64) ||| 0xf000ff000ff000ff
def x2 : Nat := (0x44444444444 <<< 256) ||| (0x4444444444444444 <<< 192) ||| (0x44444444447f00ff <<< 128) ||| (0xf00fff00fff00fff <<< 64) ||| 0xfff00fff00fff0
def x3 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x8888888888b00f0f <<< 128) ||| (0xf0f00f0f00f0f0 <<< 64) ||| 0xf0f00f0f00f0f00
def x4 : Nat := (0x33333333333 <<< 256) ||| (0x3333333333333333 <<< 192) ||| (0x3333333333000ff0 <<< 128) ||| (0xff000ff000ff00 <<< 64) ||| 0xff000ff000ff000
def x5 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x2222222222000f00 <<< 128) ||| (0xf0000f0000f000 <<< 64) ||| 0xf0000f0000f0000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5]
def ws0 : List Nat := [x0, x1, x2, x3, x4]
def ws1 : List Nat := [x0, x1, x2, x3, x4, x5]
def legalRoots : List (List Nat) := [ws0, ws1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 5 0 2 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no1 : guarded_root 5 0 1 ws1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → guarded_root 5 0 (7-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl | rfl
  · exact no0
  · exact no1
end SixPat6
namespace SixRule6
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat6.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat6.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat6.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule6
namespace SixPat7
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x4a5294a5294 <<< 256) ||| (0xa5294a5294a5294a <<< 192) ||| (0x5294a5294a400003 <<< 128) ||| (0xe00001f00000f800 <<< 64) ||| 0x7c00003e00001f
def x1 : Nat := (0x318c6318c63 <<< 256) ||| (0x18c6318c6318c631 <<< 192) ||| (0x8c6318c63180007c <<< 128) ||| (0x3e00001f0000 <<< 64) ||| 0xf800007c00003e0
def x2 : Nat := (0x18c6318c631 <<< 256) ||| (0x8c6318c6318c6318 <<< 192) ||| (0xc6318c6318c00f80 <<< 128) ||| (0x7c00003e00001 <<< 64) ||| 0xf00000f800007c00
def x3 : Nat := (0x21084210842 <<< 256) ||| (0x1084210842108421 <<< 192) ||| (0x84210842101f003 <<< 128) ||| (0xe0f801f07c00f83e <<< 64) ||| 0x7c1f003e0f801f
def x4 : Nat := (0x42108421084 <<< 256) ||| (0x2108421084210842 <<< 192) ||| (0x10842108423e007c <<< 128) ||| (0x1f003e0f801f07c0 <<< 64) ||| 0xf83e007c1f003e0
def x5 : Nat := (0x84210842108 <<< 256) ||| (0x4210842108421084 <<< 192) ||| (0x21084210843fff80 <<< 128) ||| (0x1fffc00fffe007ff <<< 64) ||| 0xf003fff801fffc00
def inputs : List Nat := [x0, x1, x2, x3, x4, x5]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 5 0 1 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → guarded_root 5 0 (7-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixPat7
namespace SixRule7
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat7.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat7.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat7.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule7
namespace SixRule8
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat4.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat4.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat4.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule8
namespace SixPat8
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x66666666666 <<< 256) ||| (0x6666666666666666 <<< 192) ||| (0x666666666640f000 <<< 128) ||| (0xf0000f0000f0000 <<< 64) ||| 0xf0000f0000f0000f
def x1 : Nat := (0x11111111111 <<< 256) ||| (0x1111111111111111 <<< 192) ||| (0x11111111110ff000 <<< 128) ||| (0xff000ff000ff000f <<< 64) ||| 0xf000ff000ff000ff
def x2 : Nat := (0x44444444444 <<< 256) ||| (0x4444444444444444 <<< 192) ||| (0x44444444447000ff <<< 128) ||| (0xff000ff000ff0 <<< 64) ||| 0xff000ff000ff00
def x3 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x8888888888bf0f0f <<< 128) ||| (0xf0f0ff0f0ff0f0ff <<< 64) ||| 0xf0ff0f0ff0f0ff0
def x4 : Nat := (0x33333333333 <<< 256) ||| (0x3333333333333333 <<< 192) ||| (0x3333333333000ff0 <<< 128) ||| (0xff000ff000ff00 <<< 64) ||| 0xff000ff000ff000
def x5 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x2222222222000f00 <<< 128) ||| (0xf0000f0000f000 <<< 64) ||| 0xf0000f0000f0000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5]
def ws0 : List Nat := [x0, x1, x2, x3, x4]
def ws1 : List Nat := [x0, x1, x2, x3, x4, x5]
def legalRoots : List (List Nat) := [ws0, ws1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 5 0 2 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no1 : guarded_root 5 0 1 ws1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → guarded_root 5 0 (7-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl | rfl
  · exact no0
  · exact no1
end SixPat8
namespace SixRule9
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat8.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat8.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat8.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule9
namespace SixPat9
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x10842108421 <<< 256) ||| (0x842108421084210 <<< 192) ||| (0x8421084210800003 <<< 128) ||| (0xff00000ffc00003f <<< 64) ||| 0xf00000ffc00003ff
def x1 : Nat := (0x21084210842 <<< 256) ||| (0x1084210842108421 <<< 192) ||| (0x842108421000f80 <<< 128) ||| (0x1f003e007c00f801 <<< 64) ||| 0xf003e007c00f801f
def x2 : Nat := (0x8421084210 <<< 256) ||| (0x8421084210842108 <<< 192) ||| (0x421084210841f07f <<< 128) ||| (0xe007c1ff801f07fe <<< 64) ||| 0x7c1ff801f07fe0
def x3 : Nat := (0x5294a5294a5 <<< 256) ||| (0x294a5294a5294a52 <<< 192) ||| (0x94a5294a52be0000 <<< 128) ||| (0xf8000003e00000 <<< 64) ||| 0xf8000003e000000
def x4 : Nat := (0x6318c6318c6 <<< 256) ||| (0x318c6318c6318c63 <<< 192) ||| (0x18c6318c6300007c <<< 128) ||| (0x1f0000007c0 <<< 64) ||| 0x1f0000007c00
def x5 : Nat := (0x84210842108 <<< 256) ||| (0x4210842108421084 <<< 192) ||| (0x21084210843fff80 <<< 128) ||| (0xfffe0003fff800 <<< 64) ||| 0xfffe0003fff8000
def x6 : Nat := (0xe739ce739ce <<< 256) ||| (0x739ce739ce739ce7 <<< 192) ||| (0x39ce739ce73ffffc <<< 128) ||| (0xfffff003ffffc0 <<< 64) ||| 0xfffff003ffffc00
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5]
def ws1 : List Nat := [x0, x1, x2, x3, x5, x6]
def ws2 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0, ws1, ws2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 5 0 1 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no1 : guarded_root 5 0 1 ws1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no2 : guarded_root 5 0 0 ws2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → guarded_root 5 0 (7-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl | rfl | rfl
  · exact no0
  · exact no1
  · exact no2
end SixPat9
namespace SixRule10
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat9.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat9.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat9.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule10
namespace SixPat10
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x44444444444 <<< 256) ||| (0x4444444444444444 <<< 192) ||| (0x444444444440f000 <<< 128) ||| (0xf00f000f00f000f0 <<< 64) ||| 0xf000f00f000f00f
def x1 : Nat := (0x44444444444 <<< 256) ||| (0x4444444444444444 <<< 192) ||| (0x44444444444f000f <<< 128) ||| (0xf000f00f000f00 <<< 64) ||| 0xf000f00f000f00f0
def x2 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x8888888888b0f0f0 <<< 128) ||| (0xf0f0f00f0f0f00f <<< 64) ||| 0xf0f00f0f0f00f0f
def x3 : Nat := (0x11111111111 <<< 256) ||| (0x1111111111111111 <<< 192) ||| (0x11111111113f0f00 <<< 128) ||| (0xff0f000ff0f000f <<< 64) ||| 0xf0f000ff0f000ff0
def x4 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x2222222222000fff <<< 128) ||| (0xf000ffff000ffff0 <<< 64) ||| 0xffff000ffff000
def inputs : List Nat := [x0, x1, x2, x3, x4]
def ws0 : List Nat := [x0, x1, x2, x3, x4]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 5 0 2 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 7) && cutFull false ws) = true → guarded_root 5 0 (7-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixPat10
namespace SixRule11
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat10.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat10.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat10.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule11
namespace SixRule12
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat9.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat9.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat9.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule12
namespace SixRule13
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat6.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat6.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat6.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule13
namespace SixRule14
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat8.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat8.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat8.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule14
namespace SixSlimRule15
open SixRule15
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 10 := by
  apply monoCutLower SixTier2.guard SixTier2.safe (rs := samples) (inp := SixPat2.inputs) (k := 8)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat2.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixTier2.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 10 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixSlimRule15
namespace SixPat11
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x42108421084 <<< 256) ||| (0x2108421084210842 <<< 192) ||| (0x1084210842000000 <<< 128) ||| (0xf801f00000003e <<< 64) ||| 0x7c0000000f801f
def x1 : Nat := (0x21084210842 <<< 256) ||| (0x1084210842108421 <<< 192) ||| (0x84210842100007c <<< 128) ||| (0x3e00001f0000 <<< 64) ||| 0xf800007c00003e0
def x2 : Nat := (0x10842108421 <<< 256) ||| (0x842108421084210 <<< 192) ||| (0x8421084210800f80 <<< 128) ||| (0x1f00000003e007c0 <<< 64) ||| 0xf801f00000
def x3 : Nat := (0x8421084210 <<< 256) ||| (0x8421084210842108 <<< 192) ||| (0x421084210841f003 <<< 128) ||| (0xe007c0007c00f801 <<< 64) ||| 0xf0001f003e007c00
def x4 : Nat := (0x94a5294a529 <<< 256) ||| (0x4a5294a5294a5294 <<< 192) ||| (0xa5294a5294800000 <<< 128) ||| (0x7fff000000001 <<< 64) ||| 0xfffc000000007fff
def x5 : Nat := (0x21084210842 <<< 256) ||| (0x1084210842108421 <<< 192) ||| (0x8421084213e0003 <<< 128) ||| (0xfff8000f8000fffe <<< 64) ||| 0x3e0003fff8000
def x6 : Nat := (0xc6318c6318c <<< 256) ||| (0x6318c6318c6318c6 <<< 192) ||| (0x318c6318c63ffffc <<< 128) ||| (0xfffff0000 <<< 64) ||| 0x3ffffc0000000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 11) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
end SixPat11
namespace SixTier11
open BaseCircuit SixMonotone
def grade (w : Nat) : Nat :=
  let s0 := w.testBit 0
  let s1 := w.testBit 5
  let s2 := w.testBit 10
  let s3 := w.testBit 15
  let s4 := w.testBit 20
  let s5 := w.testBit 25
  let s6 := w.testBit 30
  let s7 := w.testBit 35
  let s8 := w.testBit 40
  let s9 := w.testBit 45
  let s10 := w.testBit 150
  let s11 := w.testBit 151
  let s12 := w.testBit 152
  let s13 := w.testBit 153
  let s14 := w.testBit 154
  let v0 := (if s1 then 2049 else 0) ||| (if s9 then 2 else 0) ||| (if s4 then 4 else 0) ||| (if s8 then 520 else 0) ||| (if s0 then 16 else 0) ||| (if s7 then 32 else 0) ||| (if s5 then 64 else 0) ||| (if s3 then 4224 else 0) ||| (if s2 then 49408 else 0) ||| (if s6 then 9216 else 0)
  let v1 := (if s0 then 53377 else 0) ||| (if s5 then 8706 else 0) ||| (if s7 then 4 else 0) ||| (if s2 then 2120 else 0) ||| (if s1 then 1296 else 0) ||| (if s4 then 32 else 0)
  let v2 := (if s6 then 1 else 0) ||| (if s8 then 57346 else 0) ||| (if s9 then 676 else 0) ||| (if s7 then 1032 else 0) ||| (if s3 then 16 else 0) ||| (if s4 then 4160 else 0) ||| (if s5 then 2304 else 0)
  let v3 := (if s13 then 49153 else 0) ||| (if s10 then 10242 else 0) ||| (if s14 then 132 else 0) ||| (if s11 then 5192 else 0) ||| (if s12 then 816 else 0)
  let v4 := (if s12 then 6341 else 0) ||| (if s14 then 1578 else 0) ||| (if s13 then 8208 else 0) ||| (if s10 then 49408 else 0)
  let v5 := (if s14 then 16385 else 0) ||| (if s12 then 9218 else 0) ||| (if s11 then 35124 else 0) ||| (if s10 then 584 else 0) ||| (if s13 then 4224 else 0)
  SixGrade.parallelFees v0 v1 v2 v3 v4 v5
def positions : Nat → List Nat
  | 0 => [5, 0, 30, 153, 152, 154]
  | 1 => [45, 25, 40, 150, 154, 152]
  | 2 => [20, 35, 45, 154, 152, 151]
  | 3 => [40, 10, 35, 151, 154, 150]
  | 4 => [0, 5, 15, 152, 153, 151]
  | 5 => [35, 20, 45, 152, 154, 151]
  | 6 => [25, 10, 20, 151, 152, 150]
  | 7 => [15, 0, 45, 154, 152, 153]
  | 8 => [10, 5, 25, 152, 150, 151]
  | 9 => [40, 25, 45, 152, 154, 150]
  | 10 => [30, 5, 35, 151, 154, 152]
  | 11 => [5, 10, 25, 150, 152, 151]
  | 12 => [15, 0, 20, 151, 152, 153]
  | 13 => [30, 25, 40, 150, 153, 152]
  | 14 => [10, 0, 40, 153, 150, 154]
  | 15 => [10, 0, 40, 153, 150, 151]
  | _ => []
def guard := SixGrade.ranked grade positions
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : Safe guard := SixGrade.rankedSafe _ _ (by decide +kernel)
end SixTier11
namespace SixTier11Batch0
open CertPieces
open BaseCircuit SixMonotone Dec01OrderedSplit
def z0 : Nat := SixPat11.x0 &&& SixPat11.x4
def z1 : Nat := SixPat11.x1 ||| SixPat11.x5
def z2 : Nat := SixPat11.x2 ||| SixPat11.x3
def z3 : Nat := SixPat11.x2 &&& SixPat11.x6
def b0 : Branch := ⟨cutNode SixTier11.guard 9 0,kidsBinRoot false 4 SixPat11.ws0⟩
def w1 : List Nat := [z0,SixPat11.x0,SixPat11.x4,SixPat11.x1,SixPat11.x2,SixPat11.x3,SixPat11.x5,SixPat11.x6]
def b1 : Branch := ⟨cutNode SixTier11.guard 8 0,kidsBin false 2 w1⟩
def w2 : List Nat := [z1,SixPat11.x5,SixPat11.x0,SixPat11.x2,SixPat11.x3,SixPat11.x4,SixPat11.x6]
def b2 : Branch := ⟨cutNode SixTier11.guard 8 0,kidsBin false 3 w2⟩
def w3 : List Nat := [z1,SixPat11.x1,SixPat11.x0,SixPat11.x2,SixPat11.x3,SixPat11.x4,SixPat11.x6]
def b3 : Branch := ⟨cutNode SixTier11.guard 8 0,kidsBin false 3 w3⟩
def w4 : List Nat := [z1,SixPat11.x0,SixPat11.x2,SixPat11.x3,SixPat11.x4,SixPat11.x6]
def b4 : Branch := ⟨cutNode SixTier11.guard 8 0,kidsBin false 4 w4⟩
def w5 : List Nat := [z2,SixPat11.x3,SixPat11.x0,SixPat11.x1,SixPat11.x4,SixPat11.x5,SixPat11.x6]
def b5 : Branch := ⟨cutNode SixTier11.guard 8 0,kidsBin false 3 w5⟩
def w6 : List Nat := [z3,SixPat11.x2,SixPat11.x6,SixPat11.x0,SixPat11.x1,SixPat11.x3,SixPat11.x4,SixPat11.x5]
def b6 : Branch := ⟨cutNode SixTier11.guard 8 0,kidsBin false 2 w6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j0 : Piece b0 0 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j3 : Piece b0 3 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j5 : Piece b0 5 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j7 : Piece b0 7 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j10 : Piece b0 10 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j12 : Piece b0 12 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j13 : Piece b0 13 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j14 : Piece b0 14 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j16 : Piece b0 16 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j21 : Piece b0 21 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j23 : Piece b0 23 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j25 : Piece b0 25 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j28 : Piece b0 28 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j29 : Piece b0 29 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j31 : Piece b0 31 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j32 : Piece b0 32 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j33 : Piece b0 33 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j34 : Piece b0 34 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j35 : Piece b0 35 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j36 : Piece b0 36 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j37 : Piece b0 37 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j40 : Piece b0 40 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j42 : Piece b0 42 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j0 : Piece b1 0 15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j15 : Piece b1 15 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j39 : Piece b1 39 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j63 : Piece b1 63 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e1 : Tail b1 70 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1 : Tail b1 0 := (addAt b1 0 15 15 rfl p1j0 (addAt b1 15 24 39 rfl p1j15 (addAt b1 39 24 63 rfl p1j39 (addAt b1 63 7 70 rfl p1j63 e1))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r1 : cutNode SixTier11.guard 9 0 2 w1 = false := fromNode SixTier11.guard 8 9 2 w1 b1 rfl rfl (by decide) a1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j0 : Piece b2 0 17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j17 : Piece b2 17 16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j33 : Piece b2 33 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e2 : Tail b2 35 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2 : Tail b2 0 := (addAt b2 0 17 17 rfl p2j0 (addAt b2 17 16 33 rfl p2j17 (addAt b2 33 2 35 rfl p2j33 e2)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r2 : cutNode SixTier11.guard 9 0 3 w2 = false := fromNode SixTier11.guard 8 9 3 w2 b2 rfl rfl (by decide) a2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j0 : Piece b3 0 22 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j22 : Piece b3 22 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e3 : Tail b3 34 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3 : Tail b3 0 := (addAt b3 0 22 22 rfl p3j0 (addAt b3 22 12 34 rfl p3j22 e3))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r3 : cutNode SixTier11.guard 9 0 3 w3 = false := fromNode SixTier11.guard 8 9 3 w3 b3 rfl rfl (by decide) a3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j0 : Piece b4 0 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j4 : Piece b4 4 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j8 : Piece b4 8 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j13 : Piece b4 13 10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j23 : Piece b4 23 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e4 : Tail b4 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a4 : Tail b4 0 := (addAt b4 0 4 4 rfl p4j0 (addAt b4 4 4 8 rfl p4j4 (addAt b4 8 5 13 rfl p4j8 (addAt b4 13 10 23 rfl p4j13 (addAt b4 23 1 24 rfl p4j23 e4)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4 : cutNode SixTier11.guard 9 0 4 w4 = false := fromNode SixTier11.guard 8 9 4 w4 b4 rfl rfl (by decide) a4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j0 : Piece b5 0 18 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j18 : Piece b5 18 14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j32 : Piece b5 32 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e5 : Tail b5 38 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a5 : Tail b5 0 := (addAt b5 0 18 18 rfl p5j0 (addAt b5 18 14 32 rfl p5j18 (addAt b5 32 6 38 rfl p5j32 e5)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r5 : cutNode SixTier11.guard 9 0 3 w5 = false := fromNode SixTier11.guard 8 9 3 w5 b5 rfl rfl (by decide) a5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p6j0 : Piece b6 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p6j24 : Piece b6 24 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p6j48 : Piece b6 48 14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e6 : Tail b6 62 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a6 : Tail b6 0 := (addAt b6 0 24 24 rfl p6j0 (addAt b6 24 24 48 rfl p6j24 (addAt b6 48 14 62 rfl p6j48 e6)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r6 : cutNode SixTier11.guard 9 0 2 w6 = false := fromNode SixTier11.guard 8 9 2 w6 b6 rfl rfl (by decide) a6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j4 : Piece b0 4 1 := select b0 4 2 w1 (by decide +kernel) (viewStep (cutNode SixTier11.guard 9 0) b0.step rfl 2 w1 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j18 : Piece b0 18 1 := select b0 18 3 w2 (by decide +kernel) (viewStep (cutNode SixTier11.guard 9 0) b0.step rfl 3 w2 r2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j19 : Piece b0 19 1 := select b0 19 3 w3 (by decide +kernel) (viewStep (cutNode SixTier11.guard 9 0) b0.step rfl 3 w3 r3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j20 : Piece b0 20 1 := select b0 20 4 w4 (by decide +kernel) (viewStep (cutNode SixTier11.guard 9 0) b0.step rfl 4 w4 r4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j24 : Piece b0 24 1 := select b0 24 3 w5 (by decide +kernel) (viewStep (cutNode SixTier11.guard 9 0) b0.step rfl 3 w5 r5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j30 : Piece b0 30 1 := select b0 30 2 w6 (by decide +kernel) (viewStep (cutNode SixTier11.guard 9 0) b0.step rfl 2 w6 r6)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e0 : Tail b0 43 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0 : Tail b0 0 := (addAt b0 0 3 3 rfl p0j0 (addAt b0 3 1 4 rfl p0j3 (addAt b0 4 1 5 rfl p0j4 (addAt b0 5 2 7 rfl p0j5 (addAt b0 7 3 10 rfl p0j7 (addAt b0 10 2 12 rfl p0j10 (addAt b0 12 1 13 rfl p0j12 (addAt b0 13 1 14 rfl p0j13 (addAt b0 14 2 16 rfl p0j14 (addAt b0 16 2 18 rfl p0j16 (addAt b0 18 1 19 rfl p0j18 (addAt b0 19 1 20 rfl p0j19 (addAt b0 20 1 21 rfl p0j20 (addAt b0 21 2 23 rfl p0j21 (addAt b0 23 1 24 rfl p0j23 (addAt b0 24 1 25 rfl p0j24 (addAt b0 25 3 28 rfl p0j25 (addAt b0 28 1 29 rfl p0j28 (addAt b0 29 1 30 rfl p0j29 (addAt b0 30 1 31 rfl p0j30 (addAt b0 31 1 32 rfl p0j31 (addAt b0 32 1 33 rfl p0j32 (addAt b0 33 1 34 rfl p0j33 (addAt b0 34 1 35 rfl p0j34 (addAt b0 35 1 36 rfl p0j35 (addAt b0 36 1 37 rfl p0j36 (addAt b0 37 3 40 rfl p0j37 (addAt b0 40 2 42 rfl p0j40 (addAt b0 42 1 43 rfl p0j42 e0)))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : cutRoot SixTier11.guard 9 0 4 SixPat11.ws0 = false := fromRoot SixTier11.guard 9 4 SixPat11.ws0 b0 rfl (by decide) a0
end SixTier11Batch0
namespace SixTier11
open BaseCircuit SixMonotone
theorem no0 : cutRoot guard 9 0 4 SixPat11.ws0 = false := SixTier11Batch0.result
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ SixPat11.inputs.sublists, (decide (ws.length ≤ 11) && cutFull false ws) = true → cutRoot guard 9 0 (11-ws.length) ws = false := by
  intro ws hw h
  have z := SixPat11.classified ws hw h
  simp only [SixPat11.legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixTier11
namespace SixSlimRule16
open SixRule16
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 11 := by
  apply monoCutLower SixTier11.guard SixTier11.safe (rs := samples) (inp := SixPat11.inputs) (k := 9)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat11.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixTier11.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 11 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixSlimRule16
namespace SixPat12
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x51451451451 <<< 256) ||| (0x4514514514514514 <<< 192) ||| (0x5145145145000000 <<< 128) ||| (0x3f00000000000003 <<< 64) ||| 0xf00000000000003f
def x1 : Nat := (0x8208208208 <<< 256) ||| (0x2082082082082082 <<< 192) ||| (0x82082082080ffff <<< 128) ||| (0xff000000000fffff <<< 64) ||| 0xf000000000ffffff
def x2 : Nat := (0x82082082082 <<< 256) ||| (0x820820820820820 <<< 192) ||| (0x82082082083f000f <<< 128) ||| (0xc000000003f000fc <<< 64) ||| 0x3f000fc0
def x3 : Nat := (0x20820820820 <<< 256) ||| (0x8208208208208208 <<< 192) ||| (0x20820820820003f0 <<< 128) ||| (0xfc000003f00 <<< 64) ||| 0xfc000003f000
def x4 : Nat := (0x4104104104 <<< 256) ||| (0x1041041041041041 <<< 192) ||| (0x41041041040fc00 <<< 128) ||| (0x3f000fc0fc000 <<< 64) ||| 0x3f000fc0fc0000
def x5 : Nat := (0x8208208208 <<< 256) ||| (0x2082082082082082 <<< 192) ||| (0x820820820800000 <<< 128) ||| (0xfc003f00000000 <<< 64) ||| 0xfc003f000000000
def x6 : Nat := (0x30c30c30c30 <<< 256) ||| (0xc30c30c30c30c30c <<< 192) ||| (0x30c30c30c33f0000 <<< 128) ||| (0x3ffff00000 <<< 64) ||| 0x3ffff000000
def x7 : Nat := (0xc30c30c30c3 <<< 256) ||| (0xc30c30c30c30c30 <<< 192) ||| (0xc30c30c30c000000 <<< 128) ||| (0xffffc000000000 <<< 64) ||| 0xffffc0000000000
def x8 : Nat := (0xf3cf3cf3cf3 <<< 256) ||| (0xcf3cf3cf3cf3cf3c <<< 192) ||| (0xf3cf3cf3cf3f0000 <<< 128) ||| (0xfffffffff00000 <<< 64) ||| 0xfffffffff000000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6, x7, x8]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5, x6, x7]
def ws1 : List Nat := [x0, x1, x2, x3, x4, x5, x6, x7, x8]
def legalRoots : List (List Nat) := [ws0, ws1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 11) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
end SixPat12
namespace SixTier12
open BaseCircuit SixMonotone
def grade (w : Nat) : Nat :=
  let s0 := w.testBit 0
  let s1 := w.testBit 6
  let s2 := w.testBit 12
  let s3 := w.testBit 18
  let s4 := w.testBit 24
  let s5 := w.testBit 30
  let s6 := w.testBit 36
  let s7 := w.testBit 42
  let s8 := w.testBit 48
  let s9 := w.testBit 54
  let s10 := w.testBit 150
  let s11 := w.testBit 151
  let s12 := w.testBit 152
  let s13 := w.testBit 153
  let s14 := w.testBit 154
  let s15 := w.testBit 155
  let v0 := (if s2 then 40961 else 0) ||| (if s3 then 2 else 0) ||| (if s6 then 4 else 0) ||| (if s8 then 136 else 0) ||| (if s1 then 16400 else 0) ||| (if s5 then 32 else 0) ||| (if s7 then 2368 else 0) ||| (if s4 then 1536 else 0) ||| (if s9 then 4096 else 0)
  let v1 := (if s1 then 769 else 0) ||| (if s2 then 66 else 0) ||| (if s4 then 16420 else 0) ||| (if s5 then 8 else 0) ||| (if s0 then 35856 else 0) ||| (if s3 then 128 else 0) ||| (if s6 then 4096 else 0) ||| (if s7 then 8192 else 0)
  let v2 := (if s7 then 36873 else 0) ||| (if s5 then 2 else 0) ||| (if s9 then 8388 else 0) ||| (if s4 then 16 else 0) ||| (if s8 then 32 else 0) ||| (if s2 then 2816 else 0) ||| (if s1 then 1024 else 0) ||| (if s6 then 16384 else 0)
  let v3 := (if s15 then 37 else 0) ||| (if s13 then 10 else 0) ||| (if s12 then 20496 else 0) ||| (if s11 then 4032 else 0) ||| (if s14 then 40960 else 0)
  let v4 := (if s13 then 35585 else 0) ||| (if s10 then 34 else 0) ||| (if s11 then 24580 else 0) ||| (if s15 then 5336 else 0)
  let v5 := (if s11 then 36883 else 0) ||| (if s13 then 8260 else 0) ||| (if s10 then 136 else 0) ||| (if s12 then 32 else 0) ||| (if s15 then 19200 else 0) ||| (if s14 then 1024 else 0)
  SixGrade.parallelFees v0 v1 v2 v3 v4 v5
def positions : Nat → List Nat
  | 0 => [12, 6, 42, 155, 153, 151]
  | 1 => [18, 12, 30, 153, 150, 151]
  | 2 => [36, 24, 54, 155, 151, 153]
  | 3 => [48, 30, 42, 153, 155, 150]
  | 4 => [6, 0, 24, 152, 155, 151]
  | 5 => [30, 24, 48, 155, 150, 152]
  | 6 => [42, 12, 54, 151, 155, 153]
  | 7 => [48, 18, 54, 151, 155, 150]
  | 8 => [42, 6, 12, 151, 153, 155]
  | 9 => [24, 6, 12, 151, 153, 155]
  | 10 => [24, 0, 6, 151, 155, 154]
  | 11 => [42, 0, 12, 151, 153, 155]
  | 12 => [54, 36, 42, 152, 155, 151]
  | 13 => [12, 42, 54, 154, 151, 153]
  | 14 => [6, 24, 36, 152, 151, 155]
  | 15 => [12, 0, 42, 154, 153, 151]
  | _ => []
def guard := SixGrade.ranked grade positions
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : Safe guard := SixGrade.rankedSafe _ _ (by decide +kernel)
end SixTier12
namespace SixTier12Batch0
open CertPieces
open BaseCircuit SixMonotone Dec01OrderedSplit
def z0 : Nat := SixPat12.x0 &&& SixPat12.x1
def z1 : Nat := SixPat12.x1 ||| SixPat12.x5
def z2 : Nat := SixPat12.x3 ||| SixPat12.x6
def b0 : Branch := ⟨cutNode SixTier12.guard 9 0,kidsBinRoot false 3 SixPat12.ws0⟩
def w1 : List Nat := [z0,SixPat12.x1,SixPat12.x2,SixPat12.x3,SixPat12.x4,SixPat12.x5,SixPat12.x6,SixPat12.x7]
def b1 : Branch := ⟨cutNode SixTier12.guard 8 0,kidsBin false 2 w1⟩
def w2 : List Nat := [z1,SixPat12.x1,SixPat12.x0,SixPat12.x2,SixPat12.x3,SixPat12.x4,SixPat12.x6,SixPat12.x7]
def b2 : Branch := ⟨cutNode SixTier12.guard 8 0,kidsBin false 2 w2⟩
def w3 : List Nat := [z1,SixPat12.x0,SixPat12.x2,SixPat12.x3,SixPat12.x4,SixPat12.x6,SixPat12.x7]
def b3 : Branch := ⟨cutNode SixTier12.guard 8 0,kidsBin false 3 w3⟩
def w4 : List Nat := [z2,SixPat12.x0,SixPat12.x1,SixPat12.x2,SixPat12.x4,SixPat12.x5,SixPat12.x7]
def b4 : Branch := ⟨cutNode SixTier12.guard 8 0,kidsBin false 3 w4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j0 : Piece b0 0 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j2 : Piece b0 2 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j14 : Piece b0 14 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j20 : Piece b0 20 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j24 : Piece b0 24 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j27 : Piece b0 27 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j31 : Piece b0 31 11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j42 : Piece b0 42 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j45 : Piece b0 45 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j50 : Piece b0 50 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j52 : Piece b0 52 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j55 : Piece b0 55 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j56 : Piece b0 56 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j58 : Piece b0 58 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j62 : Piece b0 62 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j0 : Piece b1 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j24 : Piece b1 24 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j48 : Piece b1 48 14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e1 : Tail b1 62 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1 : Tail b1 0 := (addAt b1 0 24 24 rfl p1j0 (addAt b1 24 24 48 rfl p1j24 (addAt b1 48 14 62 rfl p1j48 e1)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r1 : cutNode SixTier12.guard 9 0 2 w1 = false := fromNode SixTier12.guard 8 9 2 w1 b1 rfl rfl (by decide) a1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j0 : Piece b2 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j24 : Piece b2 24 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j48 : Piece b2 48 14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e2 : Tail b2 62 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2 : Tail b2 0 := (addAt b2 0 24 24 rfl p2j0 (addAt b2 24 24 48 rfl p2j24 (addAt b2 48 14 62 rfl p2j48 e2)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r2 : cutNode SixTier12.guard 9 0 2 w2 = false := fromNode SixTier12.guard 8 9 2 w2 b2 rfl rfl (by decide) a2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j0 : Piece b3 0 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j7 : Piece b3 7 11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j18 : Piece b3 18 19 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j37 : Piece b3 37 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j43 : Piece b3 43 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j44 : Piece b3 44 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e3 : Tail b3 49 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3 : Tail b3 0 := (addAt b3 0 7 7 rfl p3j0 (addAt b3 7 11 18 rfl p3j7 (addAt b3 18 19 37 rfl p3j18 (addAt b3 37 6 43 rfl p3j37 (addAt b3 43 1 44 rfl p3j43 (addAt b3 44 5 49 rfl p3j44 e3))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r3 : cutNode SixTier12.guard 9 0 3 w3 = false := fromNode SixTier12.guard 8 9 3 w3 b3 rfl rfl (by decide) a3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j0 : Piece b4 0 22 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j22 : Piece b4 22 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e4 : Tail b4 34 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a4 : Tail b4 0 := (addAt b4 0 22 22 rfl p4j0 (addAt b4 22 12 34 rfl p4j22 e4))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4 : cutNode SixTier12.guard 9 0 3 w4 = false := fromNode SixTier12.guard 8 9 3 w4 b4 rfl rfl (by decide) a4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j1 : Piece b0 1 1 := select b0 1 2 w1 (by decide +kernel) (viewStep (cutNode SixTier12.guard 9 0) b0.step rfl 2 w1 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j29 : Piece b0 29 1 := select b0 29 2 w2 (by decide +kernel) (viewStep (cutNode SixTier12.guard 9 0) b0.step rfl 2 w2 r2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j30 : Piece b0 30 1 := select b0 30 3 w3 (by decide +kernel) (viewStep (cutNode SixTier12.guard 9 0) b0.step rfl 3 w3 r3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j51 : Piece b0 51 1 := select b0 51 3 w4 (by decide +kernel) (viewStep (cutNode SixTier12.guard 9 0) b0.step rfl 3 w4 r4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e0 : Tail b0 65 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0 : Tail b0 0 := (addAt b0 0 1 1 rfl p0j0 (addAt b0 1 1 2 rfl p0j1 (addAt b0 2 12 14 rfl p0j2 (addAt b0 14 6 20 rfl p0j14 (addAt b0 20 4 24 rfl p0j20 (addAt b0 24 3 27 rfl p0j24 (addAt b0 27 2 29 rfl p0j27 (addAt b0 29 1 30 rfl p0j29 (addAt b0 30 1 31 rfl p0j30 (addAt b0 31 11 42 rfl p0j31 (addAt b0 42 3 45 rfl p0j42 (addAt b0 45 5 50 rfl p0j45 (addAt b0 50 1 51 rfl p0j50 (addAt b0 51 1 52 rfl p0j51 (addAt b0 52 3 55 rfl p0j52 (addAt b0 55 1 56 rfl p0j55 (addAt b0 56 2 58 rfl p0j56 (addAt b0 58 4 62 rfl p0j58 (addAt b0 62 3 65 rfl p0j62 e0)))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : cutRoot SixTier12.guard 9 0 3 SixPat12.ws0 = false := fromRoot SixTier12.guard 9 3 SixPat12.ws0 b0 rfl (by decide) a0
end SixTier12Batch0
namespace SixTier12
open BaseCircuit SixMonotone
theorem no0 : cutRoot guard 9 0 3 SixPat12.ws0 = false := SixTier12Batch0.result
end SixTier12
namespace SixTier12Batch1
open CertPieces
open BaseCircuit SixMonotone Dec01OrderedSplit
def z0 : Nat := SixPat12.x1 ||| SixPat12.x5
def z1 : Nat := SixPat12.x5 &&& SixPat12.x8
def b0 : Branch := ⟨cutNode SixTier12.guard 9 0,kidsBinRoot false 2 SixPat12.ws1⟩
def w1 : List Nat := [z0,SixPat12.x0,SixPat12.x2,SixPat12.x3,SixPat12.x4,SixPat12.x6,SixPat12.x7,SixPat12.x8]
def b1 : Branch := ⟨cutNode SixTier12.guard 8 0,kidsBin false 2 w1⟩
def w2 : List Nat := [z1,SixPat12.x0,SixPat12.x1,SixPat12.x2,SixPat12.x3,SixPat12.x4,SixPat12.x6,SixPat12.x7]
def b2 : Branch := ⟨cutNode SixTier12.guard 8 0,kidsBin false 2 w2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j0 : Piece b0 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j24 : Piece b0 24 11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j35 : Piece b0 35 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j37 : Piece b0 37 17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j54 : Piece b0 54 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j66 : Piece b0 66 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j68 : Piece b0 68 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j75 : Piece b0 75 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j83 : Piece b0 83 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j85 : Piece b0 85 10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j96 : Piece b0 96 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j0 : Piece b1 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j24 : Piece b1 24 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j48 : Piece b1 48 15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j63 : Piece b1 63 9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e1 : Tail b1 72 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1 : Tail b1 0 := (addAt b1 0 24 24 rfl p1j0 (addAt b1 24 24 48 rfl p1j24 (addAt b1 48 15 63 rfl p1j48 (addAt b1 63 9 72 rfl p1j63 e1))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r1 : cutNode SixTier12.guard 9 0 2 w1 = false := fromNode SixTier12.guard 8 9 2 w1 b1 rfl rfl (by decide) a1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j0 : Piece b2 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j24 : Piece b2 24 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j48 : Piece b2 48 22 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e2 : Tail b2 70 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2 : Tail b2 0 := (addAt b2 0 24 24 rfl p2j0 (addAt b2 24 24 48 rfl p2j24 (addAt b2 48 22 70 rfl p2j48 e2)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r2 : cutNode SixTier12.guard 9 0 2 w2 = false := fromNode SixTier12.guard 8 9 2 w2 b2 rfl rfl (by decide) a2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j36 : Piece b0 36 1 := select b0 36 2 w1 (by decide +kernel) (viewStep (cutNode SixTier12.guard 9 0) b0.step rfl 2 w1 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j95 : Piece b0 95 1 := select b0 95 2 w2 (by decide +kernel) (viewStep (cutNode SixTier12.guard 9 0) b0.step rfl 2 w2 r2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e0 : Tail b0 98 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0 : Tail b0 0 := (addAt b0 0 24 24 rfl p0j0 (addAt b0 24 11 35 rfl p0j24 (addAt b0 35 1 36 rfl p0j35 (addAt b0 36 1 37 rfl p0j36 (addAt b0 37 17 54 rfl p0j37 (addAt b0 54 12 66 rfl p0j54 (addAt b0 66 2 68 rfl p0j66 (addAt b0 68 7 75 rfl p0j68 (addAt b0 75 8 83 rfl p0j75 (addAt b0 83 2 85 rfl p0j83 (addAt b0 85 10 95 rfl p0j85 (addAt b0 95 1 96 rfl p0j95 (addAt b0 96 2 98 rfl p0j96 e0)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : cutRoot SixTier12.guard 9 0 2 SixPat12.ws1 = false := fromRoot SixTier12.guard 9 2 SixPat12.ws1 b0 rfl (by decide) a0
end SixTier12Batch1
namespace SixTier12
open BaseCircuit SixMonotone
theorem no1 : cutRoot guard 9 0 2 SixPat12.ws1 = false := SixTier12Batch1.result
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ SixPat12.inputs.sublists, (decide (ws.length ≤ 11) && cutFull false ws) = true → cutRoot guard 9 0 (11-ws.length) ws = false := by
  intro ws hw h
  have z := SixPat12.classified ws hw h
  simp only [SixPat12.legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl | rfl
  · exact no0
  · exact no1
end SixTier12
namespace SixSlimRule17
open SixRule17
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 11 := by
  apply monoCutLower SixTier12.guard SixTier12.safe (rs := samples) (inp := SixPat12.inputs) (k := 9)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat12.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixTier12.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 11 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixSlimRule17
namespace SixSlimRule18
open SixRule18
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 10 := by
  apply monoCutLower SixTier2.guard SixTier2.safe (rs := samples) (inp := SixPat2.inputs) (k := 8)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat2.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixTier2.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 10 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixSlimRule18
namespace SixPat13
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x86186186186 <<< 256) ||| (0x1861861861861861 <<< 192) ||| (0x8618618618400000 <<< 128) ||| (0xfc0000000fc000 <<< 64) ||| 0xfc0000000fc0
def x1 : Nat := (0x28a28a28a28 <<< 256) ||| (0xa28a28a28a28a28a <<< 192) ||| (0x28a28a28a280000f <<< 128) ||| (0xc0000000fc000000 <<< 64) ||| 0xfc0000000fc0000
def x2 : Nat := (0x1c71c71c71c <<< 256) ||| (0x71c71c71c71c71c7 <<< 192) ||| (0x1c71c71c71ff0000 <<< 128) ||| (0x3f00000003f00 <<< 64) ||| 0x3f00000003f
def x3 : Nat := (0x41041041041 <<< 256) ||| (0x410410410410410 <<< 192) ||| (0x41041041043f03f0 <<< 128) ||| (0x3f03f00003f03 <<< 64) ||| 0xf00003f03f00003f
def x4 : Nat := (0x10410410410 <<< 256) ||| (0x4104104104104104 <<< 192) ||| (0x104104104100fc00 <<< 128) ||| (0x3f000fc003f000fc <<< 64) ||| 0x3f000fc003f000
def x5 : Nat := (0x61861861861 <<< 256) ||| (0x8618618618618618 <<< 192) ||| (0x6186186186000000 <<< 128) ||| (0x3ffc000003ffc000 <<< 64) ||| 0x3ffc000003ffc0
def x6 : Nat := (0x82082082082 <<< 256) ||| (0x820820820820820 <<< 192) ||| (0x820820820800ffff <<< 128) ||| (0xc0000ffffc0000ff <<< 64) ||| 0xffc0000ffffc0000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 8) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 6 0 1 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 8) && cutFull false ws) = true → guarded_root 6 0 (8-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixPat13
namespace SixRule19
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 8 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat13.inputs) (k := 6)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat13.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat13.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 8 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule19
namespace SixSlimRule20
open SixRule20
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 11 := by
  apply monoCutLower SixTier0.guard SixTier0.safe (rs := samples) (inp := SixPat0.inputs) (k := 9)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat0.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixTier0.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 11 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixSlimRule20
namespace SixRule21
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat10.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat10.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat10.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule21
namespace SixPat14
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x6318c6318c6 <<< 256) ||| (0x318c6318c6318c63 <<< 192) ||| (0x18c6318c6300007c <<< 128) ||| (0x1f0000007c1f0000 <<< 64) ||| 0x7c1f0000007c1f
def x1 : Nat := (0x84210842108 <<< 256) ||| (0x4210842108421084 <<< 192) ||| (0x2108421084000003 <<< 128) ||| (0xff00000003ff0000 <<< 64) ||| 0x3ff00000003ff
def x2 : Nat := (0x8421084210 <<< 256) ||| (0x8421084210842108 <<< 192) ||| (0x42108421087fff83 <<< 128) ||| (0xe0003fff83e0003f <<< 64) ||| 0xff83e0003fff83e0
def x3 : Nat := (0x10842108421 <<< 256) ||| (0x842108421084210 <<< 192) ||| (0x8421084210800ffc <<< 128) ||| (0x7c00ffc0007c0 <<< 64) ||| 0xffc0007c00ffc00
def x4 : Nat := (0x21084210842 <<< 256) ||| (0x1084210842108421 <<< 192) ||| (0x84210842101f000 <<< 128) ||| (0xf801f00000f801 <<< 64) ||| 0xf00000f801f00000
def x5 : Nat := (0xc6318c6318c <<< 256) ||| (0x6318c6318c6318c6 <<< 192) ||| (0x318c6318c63e0000 <<< 128) ||| (0xfffe000000fffe <<< 64) ||| 0xfffe000000
def x6 : Nat := (0x84210842108 <<< 256) ||| (0x4210842108421084 <<< 192) ||| (0x2108421084000000 <<< 128) ||| (0xffc0000000ffc0 <<< 64) ||| 0xffc0000000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5]
def ws1 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0, ws1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 9) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
open BaseCircuit Dec01Guarded CertPieces
def q0b0 : Branch := ⟨guarded_node 7 0,kidsBinRoot false 3 ws0⟩
theorem q0p0a0 : Piece q0b0 0 7 := by decide +kernel
theorem q0p0a7 : Piece q0b0 7 12 := by decide +kernel
theorem q0p0a19 : Piece q0b0 19 7 := by decide +kernel
theorem q0p0a26 : Piece q0b0 26 5 := by decide +kernel
theorem q0e0 : Tail q0b0 31 := by decide +kernel
theorem no0 : guarded_root 7 0 3 ws0 = false := signedRoot 7 3 ws0 q0b0 rfl (by decide) (stitch q0b0 0 [(7,7),(12,19),(7,26),(5,31)] ⟨rfl,q0p0a0,rfl,q0p0a7,rfl,q0p0a19,rfl,q0p0a26,q0e0⟩)
def q1b0 : Branch := ⟨guarded_node 7 0,kidsBinRoot false 2 ws1⟩
theorem q1p0a0 : Piece q1b0 0 10 := by decide +kernel
theorem q1p0a10 : Piece q1b0 10 18 := by decide +kernel
theorem q1p0a28 : Piece q1b0 28 7 := by decide +kernel
theorem q1p0a35 : Piece q1b0 35 10 := by decide +kernel
theorem q1p0a45 : Piece q1b0 45 10 := by decide +kernel
theorem q1e0 : Tail q1b0 55 := by decide +kernel
theorem no1 : guarded_root 7 0 2 ws1 = false := signedRoot 7 2 ws1 q1b0 rfl (by decide) (stitch q1b0 0 [(10,10),(18,28),(7,35),(10,45),(10,55)] ⟨rfl,q1p0a0,rfl,q1p0a10,rfl,q1p0a28,rfl,q1p0a35,rfl,q1p0a45,q1e0⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 9) && cutFull false ws) = true → guarded_root 7 0 (9-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl | rfl
  · exact no0
  · exact no1
end SixPat14
namespace SixRule22
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 9 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat14.inputs) (k := 7)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat14.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat14.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 9 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule22
namespace SixPat15
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x11111111111 <<< 256) ||| (0x1111111111111111 <<< 192) ||| (0x11111111110f0000 <<< 128) ||| (0xf000f0000f000f00 <<< 64) ||| 0xf000f0000f000f
def x1 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x888888888880000f <<< 128) ||| (0xf00000f00f0000 <<< 64) ||| 0xf00f00000f00f00
def x2 : Nat := (0x44444444444 <<< 256) ||| (0x4444444444444444 <<< 192) ||| (0x44444444447000f0 <<< 128) ||| (0xf0f000f00f0f000 <<< 64) ||| 0xf00f0f000f00f0f0
def x3 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x8888888888bf0f00 <<< 128) ||| (0xff0f00000ff0f <<< 64) ||| 0xff0f00000ff
def x4 : Nat := (0x11111111111 <<< 256) ||| (0x1111111111111111 <<< 192) ||| (0x111111111100f000 <<< 128) ||| (0xff00f0000ff00f0 <<< 64) ||| 0xff00f0000ff00
def x5 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x222222222200ffff <<< 128) ||| (0xf0000fffff0000ff <<< 64) ||| 0xfff0000fffff0000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 9) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
open BaseCircuit Dec01Guarded CertPieces
def q0b0 : Branch := ⟨guarded_node 7 0,kidsBinRoot false 3 ws0⟩
def q0v1 : Nat := x0 ||| x4
def q0w1 : List Nat := [q0v1,x1,x2,x3,x5]
def q0b1 : Branch := ⟨guarded_node 6 0,kidsBin false 3 q0w1⟩
theorem q0p0a0 : Piece q0b0 0 3 := by decide +kernel
theorem q0p0a3 : Piece q0b0 3 4 := by decide +kernel
theorem q0p0a7 : Piece q0b0 7 1 := by decide +kernel
theorem q0p0a8 : Piece q0b0 8 1 := by decide +kernel
theorem q0p1a0 : Piece q0b1 0 8 := by decide +kernel
theorem q0p1a8 : Piece q0b1 8 11 := by decide +kernel
theorem q0e1 : Tail q0b1 19 := by decide +kernel
theorem q0r1 : guarded_node 7 0 3 q0w1 = false := signedNode 6 7 3 q0w1 q0b1 rfl rfl (by decide) (stitch q0b1 0 [(8,8),(11,19)] ⟨rfl,q0p1a0,rfl,q0p1a8,q0e1⟩)
theorem q0p0a9 : Piece q0b0 9 1 := select q0b0 9 3 q0w1 (by decide +kernel) (viewStep (guarded_node 7 0) q0b0.step rfl 3 q0w1 q0r1)
theorem q0p0a10 : Piece q0b0 10 5 := by decide +kernel
theorem q0p0a15 : Piece q0b0 15 3 := by decide +kernel
theorem q0p0a18 : Piece q0b0 18 2 := by decide +kernel
theorem q0p0a20 : Piece q0b0 20 3 := by decide +kernel
theorem q0p0a23 : Piece q0b0 23 2 := by decide +kernel
theorem q0p0a25 : Piece q0b0 25 1 := by decide +kernel
theorem q0p0a26 : Piece q0b0 26 2 := by decide +kernel
theorem q0p0a28 : Piece q0b0 28 3 := by decide +kernel
theorem q0p0a31 : Piece q0b0 31 3 := by decide +kernel
theorem q0e0 : Tail q0b0 34 := by decide +kernel
theorem no0 : guarded_root 7 0 3 ws0 = false := signedRoot 7 3 ws0 q0b0 rfl (by decide) (stitch q0b0 0 [(3,3),(4,7),(1,8),(1,9),(1,10),(5,15),(3,18),(2,20),(3,23),(2,25),(1,26),(2,28),(3,31),(3,34)] ⟨rfl,q0p0a0,rfl,q0p0a3,rfl,q0p0a7,rfl,q0p0a8,rfl,q0p0a9,rfl,q0p0a10,rfl,q0p0a15,rfl,q0p0a18,rfl,q0p0a20,rfl,q0p0a23,rfl,q0p0a25,rfl,q0p0a26,rfl,q0p0a28,rfl,q0p0a31,q0e0⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 9) && cutFull false ws) = true → guarded_root 7 0 (9-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixPat15
namespace SixRule23
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 9 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat15.inputs) (k := 7)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat15.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat15.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 9 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule23
namespace SixRule24
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat3.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat3.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat3.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule24
namespace SixPat16
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x44891224489 <<< 256) ||| (0x1224489122448912 <<< 192) ||| (0x244891224480001f <<< 128) ||| (0xc07f000000001fc0 <<< 64) ||| 0x7f000000001fc07f
def x1 : Nat := (0xa142850a142 <<< 256) ||| (0x850a142850a14285 <<< 192) ||| (0xa142850a1780000 <<< 128) ||| (0x7f0003f8000000 <<< 64) ||| 0x7f0003f80000007f
def x2 : Nat := (0x2850a142850 <<< 256) ||| (0xa142850a142850a1 <<< 192) ||| (0x42850a1428400fe0 <<< 128) ||| (0x3f800000000fe03f <<< 64) ||| 0x800000000fe03f80
def x3 : Nat := (0x42850a14285 <<< 256) ||| (0xa142850a142850a <<< 192) ||| (0x142850a142800000 <<< 128) ||| (0x3f8001fc0000003f <<< 64) ||| 0x8001fc0000003f80
def x4 : Nat := (0x83060c18306 <<< 256) ||| (0xc183060c183060c <<< 192) ||| (0x183060c18307f000 <<< 128) ||| (0xfe0007f00000 <<< 64) ||| 0xfe0007f0000000
def x5 : Nat := (0x10204081020 <<< 256) ||| (0x4081020408102040 <<< 192) ||| (0x810204081007ffff <<< 128) ||| (0xc000000007ffffc0 <<< 64) ||| 0x7ffffc000
def x6 : Nat := (0x1c3870e1c38 <<< 256) ||| (0x70e1c3870e1c3870 <<< 192) ||| (0xe1c3870e1c380000 <<< 128) ||| (0xfffff8000000 <<< 64) ||| 0xfffff800000000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 10) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
open BaseCircuit Dec01Guarded CertPieces
def q0b0 : Branch := ⟨guarded_node 8 0,kidsBinRoot false 3 ws0⟩
theorem q0p0a0 : Piece q0b0 0 5 := by decide +kernel
theorem q0p0a5 : Piece q0b0 5 3 := by decide +kernel
theorem q0p0a8 : Piece q0b0 8 6 := by decide +kernel
theorem q0p0a14 : Piece q0b0 14 5 := by decide +kernel
theorem q0p0a19 : Piece q0b0 19 3 := by decide +kernel
theorem q0p0a22 : Piece q0b0 22 4 := by decide +kernel
theorem q0p0a26 : Piece q0b0 26 3 := by decide +kernel
theorem q0p0a29 : Piece q0b0 29 5 := by decide +kernel
theorem q0p0a34 : Piece q0b0 34 2 := by decide +kernel
theorem q0p0a36 : Piece q0b0 36 4 := by decide +kernel
theorem q0p0a40 : Piece q0b0 40 4 := by decide +kernel
theorem q0p0a44 : Piece q0b0 44 1 := by decide +kernel
theorem q0e0 : Tail q0b0 45 := by decide +kernel
theorem no0 : guarded_root 8 0 3 ws0 = false := signedRoot 8 3 ws0 q0b0 rfl (by decide) (stitch q0b0 0 [(5,5),(3,8),(6,14),(5,19),(3,22),(4,26),(3,29),(5,34),(2,36),(4,40),(4,44),(1,45)] ⟨rfl,q0p0a0,rfl,q0p0a5,rfl,q0p0a8,rfl,q0p0a14,rfl,q0p0a19,rfl,q0p0a22,rfl,q0p0a26,rfl,q0p0a29,rfl,q0p0a34,rfl,q0p0a36,rfl,q0p0a40,rfl,q0p0a44,q0e0⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 10) && cutFull false ws) = true → guarded_root 8 0 (10-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixPat16
namespace SixRule25
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 10 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat16.inputs) (k := 8)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat16.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat16.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 10 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule25
namespace SixRule26
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat1.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat1.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat1.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule26
namespace SixRule27
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat7.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat7.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat7.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule27
namespace SixPat17
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x4a952a54a95 <<< 256) ||| (0x2a54a952a54a952a <<< 192) ||| (0x54a952a54a87f000 <<< 128) ||| (0xfe000 <<< 64) ||| 0x1fc000
def x1 : Nat := (0x91224489122 <<< 256) ||| (0x4489122448912244 <<< 192) ||| (0x891224489100001f <<< 128) ||| (0xc0000003f800003f <<< 64) ||| 0x80000007f000007f
def x2 : Nat := (0x20408102040 <<< 256) ||| (0x8102040810204081 <<< 192) ||| (0x204081020780fe0 <<< 128) ||| (0x7f01fc07f01fc0 <<< 64) ||| 0xfe03f80fe03f80
def x3 : Nat := (0x40810204081 <<< 256) ||| (0x204081020408102 <<< 192) ||| (0x408102040800fff <<< 128) ||| (0xc000fe0000001fff <<< 64) ||| 0x8001fc0000003fff
def x4 : Nat := (0x850a142850a <<< 256) ||| (0x142850a142850a14 <<< 192) ||| (0x2850a142853ff000 <<< 128) ||| (0x3f80fe0007ffe000 <<< 64) ||| 0x7f01fc000fffc000
def x5 : Nat := (0x60c183060c <<< 256) ||| (0x183060c183060c18 <<< 192) ||| (0x3060c18306000000 <<< 128) ||| (0x3f80fffff8000000 <<< 64) ||| 0x7f01fffff0000000
def x6 : Nat := (0x183060c1830 <<< 256) ||| (0x60c183060c183060 <<< 192) ||| (0xc183060c18000000 <<< 128) ||| (0x3fff000000000000 <<< 64) ||| 0x7ffe000000000000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 10) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
end SixPat17
namespace SixTier17
open BaseCircuit SixMonotone
def grade (w : Nat) : Nat :=
  let s0 := w.testBit 0
  let s1 := w.testBit 7
  let s2 := w.testBit 14
  let s3 := w.testBit 21
  let s4 := w.testBit 28
  let s5 := w.testBit 35
  let s6 := w.testBit 42
  let s7 := w.testBit 49
  let s8 := w.testBit 56
  let s9 := w.testBit 150
  let s10 := w.testBit 151
  let s11 := w.testBit 152
  let s12 := w.testBit 153
  let s13 := w.testBit 154
  let s14 := w.testBit 155
  let s15 := w.testBit 156
  let v0 := (if s5 then 129 else 0) ||| (if s0 then 32770 else 0) ||| (if s3 then 4100 else 0) ||| (if s8 then 1128 else 0) ||| (if s7 then 8464 else 0) ||| (if s2 then 512 else 0) ||| (if s1 then 18432 else 0)
  let v1 := (if s4 then 8195 else 0) ||| (if s2 then 37124 else 0) ||| (if s3 then 168 else 0) ||| (if s5 then 1104 else 0) ||| (if s1 then 512 else 0) ||| (if s0 then 18432 else 0)
  let v2 := (if s7 then 23661 else 0) ||| (if s6 then 2 else 0) ||| (if s8 then 8464 else 0) ||| (if s4 then 32896 else 0) ||| (if s3 then 512 else 0)
  let v3 := (if s15 then 6145 else 0) ||| (if s13 then 41234 else 0) ||| (if s14 then 16388 else 0) ||| (if s9 then 1640 else 0) ||| (if s11 then 128 else 0)
  let v4 := (if s9 then 22533 else 0) ||| (if s10 then 2 else 0) ||| (if s12 then 8 else 0) ||| (if s15 then 34064 else 0) ||| (if s14 then 8224 else 0) ||| (if s11 then 64 else 0) ||| (if s13 then 640 else 0)
  let v5 := (if s12 then 1 else 0) ||| (if s11 then 4102 else 0) ||| (if s13 then 1128 else 0) ||| (if s9 then 8592 else 0) ||| (if s10 then 51712 else 0)
  SixGrade.parallelFees v0 v1 v2 v3 v4 v5
def positions : Nat → List Nat
  | 0 => [35, 28, 49, 156, 150, 153]
  | 1 => [0, 28, 42, 154, 151, 152]
  | 2 => [21, 14, 49, 155, 150, 152]
  | 3 => [56, 21, 49, 150, 153, 154]
  | 4 => [49, 35, 56, 154, 156, 150]
  | 5 => [56, 21, 49, 150, 155, 154]
  | 6 => [56, 35, 49, 150, 152, 154]
  | 7 => [35, 21, 28, 152, 154, 150]
  | 8 => [49, 14, 56, 154, 156, 150]
  | 9 => [14, 7, 21, 150, 154, 151]
  | 10 => [56, 35, 49, 150, 156, 154]
  | 11 => [7, 0, 49, 156, 150, 151]
  | 12 => [21, 14, 49, 156, 150, 152]
  | 13 => [49, 28, 56, 154, 155, 150]
  | 14 => [7, 0, 49, 155, 150, 151]
  | 15 => [0, 14, 28, 154, 156, 151]
  | _ => []
def guard := SixGrade.ranked grade positions
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : Safe guard := SixGrade.rankedSafe _ _ (by decide +kernel)
end SixTier17
namespace SixTier17Batch0
open CertPieces
open BaseCircuit SixMonotone Dec01OrderedSplit
def b0 : Branch := ⟨cutNode SixTier17.guard 8 0,kidsBinRoot false 3 SixPat17.ws0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j0 : Piece b0 0 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j8 : Piece b0 8 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j20 : Piece b0 20 18 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j38 : Piece b0 38 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j45 : Piece b0 45 9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e0 : Tail b0 54 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0 : Tail b0 0 := (addAt b0 0 8 8 rfl p0j0 (addAt b0 8 12 20 rfl p0j8 (addAt b0 20 18 38 rfl p0j20 (addAt b0 38 7 45 rfl p0j38 (addAt b0 45 9 54 rfl p0j45 e0)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : cutRoot SixTier17.guard 8 0 3 SixPat17.ws0 = false := fromRoot SixTier17.guard 8 3 SixPat17.ws0 b0 rfl (by decide) a0
end SixTier17Batch0
namespace SixTier17
open BaseCircuit SixMonotone
theorem no0 : cutRoot guard 8 0 3 SixPat17.ws0 = false := SixTier17Batch0.result
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ SixPat17.inputs.sublists, (decide (ws.length ≤ 10) && cutFull false ws) = true → cutRoot guard 8 0 (10-ws.length) ws = false := by
  intro ws hw h
  have z := SixPat17.classified ws hw h
  simp only [SixPat17.legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixTier17
namespace SixSlimRule28
open SixRule28
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 10 := by
  apply monoCutLower SixTier17.guard SixTier17.safe (rs := samples) (inp := SixPat17.inputs) (k := 8)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat17.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixTier17.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 10 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixSlimRule28
namespace SixPat18
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x30c30c30c30 <<< 256) ||| (0xc30c30c30c30c30c <<< 192) ||| (0x30c30c30c33f0000 <<< 128) ||| (0x3f00000000 <<< 64) ||| 0x3f00000000003f
def x1 : Nat := (0x41041041041 <<< 256) ||| (0x410410410410410 <<< 192) ||| (0x4104104104000000 <<< 128) ||| (0xfc0fc0000000fc <<< 64) ||| 0xfc0000000fc0fc0
def x2 : Nat := (0x4104104104 <<< 256) ||| (0x1041041041041041 <<< 192) ||| (0x41041041040000f <<< 128) ||| (0xff03f000000fff03 <<< 64) ||| 0xf000000fff03f000
def x3 : Nat := (0x8208208208 <<< 256) ||| (0x2082082082082082 <<< 192) ||| (0x820820820bf03f0 <<< 128) ||| (0x3ffff03f00003 <<< 64) ||| 0xffff03f00003ffff
def x4 : Nat := (0x92492492492 <<< 256) ||| (0x4924924924924924 <<< 192) ||| (0x924924924900fff0 <<< 128) ||| (0x3ffc0000fff03ffc <<< 64) ||| 0xfff03ffc0000
def x5 : Nat := (0x61861861861 <<< 256) ||| (0x8618618618618618 <<< 192) ||| (0x618618618600fc0f <<< 128) ||| (0xc0000000fc0fc000 <<< 64) ||| 0xfc0fc0000000
def x6 : Nat := (0x82082082082 <<< 256) ||| (0x820820820820820 <<< 192) ||| (0x820820820800fff0 <<< 128) ||| (0xfff00000 <<< 64) ||| 0xfff000000000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5]
def ws1 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0, ws1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 9) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
open BaseCircuit Dec01Guarded CertPieces
def q0b0 : Branch := ⟨guarded_node 7 0,kidsBinRoot false 3 ws0⟩
def q0v1 : Nat := x0 &&& x3
def q0w1 : List Nat := [q0v1,x3,x1,x2,x4,x5]
def q0b1 : Branch := ⟨guarded_node 6 0,kidsBin false 2 q0w1⟩
def q0v2 : Nat := x1 ||| x5
def q0w2 : List Nat := [q0v2,x0,x2,x3,x4]
def q0b2 : Branch := ⟨guarded_node 6 0,kidsBin false 3 q0w2⟩
def q0v3 : Nat := x2 ||| x3
def q0w3 : List Nat := [q0v3,x2,x3,x0,x1,x4,x5]
def q0b3 : Branch := ⟨guarded_node 6 0,kidsBin false 1 q0w3⟩
theorem q0p0a0 : Piece q0b0 0 3 := by decide +kernel
theorem q0p0a3 : Piece q0b0 3 2 := by decide +kernel
theorem q0p1a0 : Piece q0b1 0 28 := by decide +kernel
theorem q0p1a28 : Piece q0b1 28 4 := by decide +kernel
theorem q0e1 : Tail q0b1 32 := by decide +kernel
theorem q0r1 : guarded_node 7 0 2 q0w1 = false := signedNode 6 7 2 q0w1 q0b1 rfl rfl (by decide) (stitch q0b1 0 [(28,28),(4,32)] ⟨rfl,q0p1a0,rfl,q0p1a28,q0e1⟩)
theorem q0p0a5 : Piece q0b0 5 1 := select q0b0 5 2 q0w1 (by decide +kernel) (viewStep (guarded_node 7 0) q0b0.step rfl 2 q0w1 q0r1)
theorem q0p0a6 : Piece q0b0 6 7 := by decide +kernel
theorem q0p0a13 : Piece q0b0 13 2 := by decide +kernel
theorem q0p0a15 : Piece q0b0 15 1 := by decide +kernel
theorem q0p0a16 : Piece q0b0 16 1 := by decide +kernel
theorem q0p0a17 : Piece q0b0 17 3 := by decide +kernel
theorem q0p0a20 : Piece q0b0 20 1 := by decide +kernel
theorem q0p0a21 : Piece q0b0 21 1 := by decide +kernel
theorem q0p0a22 : Piece q0b0 22 1 := by decide +kernel
theorem q0p2a0 : Piece q0b2 0 11 := by decide +kernel
theorem q0p2a11 : Piece q0b2 11 2 := by decide +kernel
theorem q0e2 : Tail q0b2 13 := by decide +kernel
theorem q0r2 : guarded_node 7 0 3 q0w2 = false := signedNode 6 7 3 q0w2 q0b2 rfl rfl (by decide) (stitch q0b2 0 [(11,11),(2,13)] ⟨rfl,q0p2a0,rfl,q0p2a11,q0e2⟩)
theorem q0p0a23 : Piece q0b0 23 1 := select q0b0 23 3 q0w2 (by decide +kernel) (viewStep (guarded_node 7 0) q0b0.step rfl 3 q0w2 q0r2)
theorem q0p0a24 : Piece q0b0 24 1 := by decide +kernel
theorem q0p3a0 : Piece q0b3 0 27 := by decide +kernel
theorem q0p3a27 : Piece q0b3 27 3 := by decide +kernel
theorem q0e3 : Tail q0b3 30 := by decide +kernel
theorem q0r3 : guarded_node 7 0 1 q0w3 = false := signedNode 6 7 1 q0w3 q0b3 rfl rfl (by decide) (stitch q0b3 0 [(27,27),(3,30)] ⟨rfl,q0p3a0,rfl,q0p3a27,q0e3⟩)
theorem q0p0a25 : Piece q0b0 25 1 := select q0b0 25 1 q0w3 (by decide +kernel) (viewStep (guarded_node 7 0) q0b0.step rfl 1 q0w3 q0r3)
theorem q0p0a26 : Piece q0b0 26 2 := by decide +kernel
theorem q0p0a28 : Piece q0b0 28 2 := by decide +kernel
theorem q0p0a30 : Piece q0b0 30 2 := by decide +kernel
theorem q0p0a32 : Piece q0b0 32 2 := by decide +kernel
theorem q0p0a34 : Piece q0b0 34 2 := by decide +kernel
theorem q0e0 : Tail q0b0 36 := by decide +kernel
theorem no0 : guarded_root 7 0 3 ws0 = false := signedRoot 7 3 ws0 q0b0 rfl (by decide) (stitch q0b0 0 [(3,3),(2,5),(1,6),(7,13),(2,15),(1,16),(1,17),(3,20),(1,21),(1,22),(1,23),(1,24),(1,25),(1,26),(2,28),(2,30),(2,32),(2,34),(2,36)] ⟨rfl,q0p0a0,rfl,q0p0a3,rfl,q0p0a5,rfl,q0p0a6,rfl,q0p0a13,rfl,q0p0a15,rfl,q0p0a16,rfl,q0p0a17,rfl,q0p0a20,rfl,q0p0a21,rfl,q0p0a22,rfl,q0p0a23,rfl,q0p0a24,rfl,q0p0a25,rfl,q0p0a26,rfl,q0p0a28,rfl,q0p0a30,rfl,q0p0a32,rfl,q0p0a34,q0e0⟩)
def q1b0 : Branch := ⟨guarded_node 7 0,kidsBinRoot false 2 ws1⟩
theorem q1p0a0 : Piece q1b0 0 9 := by decide +kernel
theorem q1p0a9 : Piece q1b0 9 12 := by decide +kernel
theorem q1p0a21 : Piece q1b0 21 8 := by decide +kernel
theorem q1p0a29 : Piece q1b0 29 2 := by decide +kernel
theorem q1p0a31 : Piece q1b0 31 3 := by decide +kernel
theorem q1p0a34 : Piece q1b0 34 7 := by decide +kernel
theorem q1p0a41 : Piece q1b0 41 5 := by decide +kernel
theorem q1p0a46 : Piece q1b0 46 7 := by decide +kernel
theorem q1p0a53 : Piece q1b0 53 4 := by decide +kernel
theorem q1e0 : Tail q1b0 57 := by decide +kernel
theorem no1 : guarded_root 7 0 2 ws1 = false := signedRoot 7 2 ws1 q1b0 rfl (by decide) (stitch q1b0 0 [(9,9),(12,21),(8,29),(2,31),(3,34),(7,41),(5,46),(7,53),(4,57)] ⟨rfl,q1p0a0,rfl,q1p0a9,rfl,q1p0a21,rfl,q1p0a29,rfl,q1p0a31,rfl,q1p0a34,rfl,q1p0a41,rfl,q1p0a46,rfl,q1p0a53,q1e0⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 9) && cutFull false ws) = true → guarded_root 7 0 (9-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl | rfl
  · exact no0
  · exact no1
end SixPat18
namespace SixRule29
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 9 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat18.inputs) (k := 7)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat18.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat18.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 9 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule29
namespace SixRule32
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 7 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat6.inputs) (k := 5)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat6.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat6.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 7 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule32
namespace SixPat22
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x850a142850a <<< 256) ||| (0x142850a142850a14 <<< 192) ||| (0x2850a1428538001f <<< 128) ||| (0xc000000007f0003f <<< 64) ||| 0x800000000fe0007f
def x1 : Nat := (0x42850a14285 <<< 256) ||| (0xa142850a142850a <<< 192) ||| (0x142850a142800fe0 <<< 128) ||| (0xfe0000001fc0 <<< 64) ||| 0x1fc0000003f80
def x2 : Nat := (0x8102040810 <<< 256) ||| (0x2040810204081020 <<< 192) ||| (0x408102040807f000 <<< 128) ||| (0x1fff80fe000 <<< 64) ||| 0x3fff01fc000
def x3 : Nat := (0x20408102040 <<< 256) ||| (0x8102040810204081 <<< 192) ||| (0x20408102047ffff <<< 128) ||| (0xc07f0000000fffff <<< 64) ||| 0x80fe0000001fffff
def x4 : Nat := (0x50a142850a1 <<< 256) ||| (0x42850a142850a142 <<< 192) ||| (0x850a142850b80000 <<< 128) ||| (0x3fff0003fff00000 <<< 64) ||| 0x7ffe0007ffe00000
def x5 : Nat := (0x83060c18306 <<< 256) ||| (0xc183060c183060c <<< 192) ||| (0x183060c183000000 <<< 128) ||| (0x3f8001fc00000000 <<< 64) ||| 0x7f0003f800000000
def x6 : Nat := (0x1c3870e1c38 <<< 256) ||| (0x70e1c3870e1c3870 <<< 192) ||| (0xe1c3870e1c000000 <<< 128) ||| (0x3ffffe0000000000 <<< 64) ||| 0x7ffffc0000000000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 10) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
end SixPat22
namespace SixTier22
open BaseCircuit SixMonotone
def grade (w : Nat) : Nat :=
  let s0 := w.testBit 0
  let s1 := w.testBit 7
  let s2 := w.testBit 14
  let s3 := w.testBit 21
  let s4 := w.testBit 28
  let s5 := w.testBit 35
  let s6 := w.testBit 42
  let s7 := w.testBit 49
  let s8 := w.testBit 56
  let s9 := w.testBit 150
  let s10 := w.testBit 151
  let s11 := w.testBit 152
  let s12 := w.testBit 153
  let s13 := w.testBit 154
  let s14 := w.testBit 155
  let s15 := w.testBit 156
  let v0 := (if s4 then 1 else 0) ||| (if s0 then 16418 else 0) ||| (if s1 then 32772 else 0) ||| (if s2 then 8200 else 0) ||| (if s8 then 144 else 0) ||| (if s5 then 64 else 0) ||| (if s7 then 1280 else 0) ||| (if s6 then 4608 else 0) ||| (if s3 then 2048 else 0)
  let v1 := (if s3 then 3 else 0) ||| (if s6 then 4 else 0) ||| (if s0 then 35080 else 0) ||| (if s4 then 208 else 0) ||| (if s1 then 30240 else 0)
  let v2 := (if s5 then 153 else 0) ||| (if s7 then 2566 else 0) ||| (if s3 then 16672 else 0) ||| (if s8 then 64 else 0) ||| (if s6 then 33792 else 0) ||| (if s2 then 4096 else 0) ||| (if s4 then 8192 else 0)
  let v3 := (if s11 then 9 else 0) ||| (if s15 then 70 else 0) ||| (if s14 then 144 else 0) ||| (if s10 then 9248 else 0) ||| (if s13 then 33024 else 0) ||| (if s9 then 6656 else 0) ||| (if s12 then 16384 else 0)
  let v4 := (if s14 then 8201 else 0) ||| (if s9 then 6 else 0) ||| (if s11 then 49200 else 0) ||| (if s12 then 64 else 0) ||| (if s13 then 128 else 0) ||| (if s15 then 7936 else 0)
  let v5 := (if s10 then 5 else 0) ||| (if s13 then 2050 else 0) ||| (if s9 then 58664 else 0) ||| (if s15 then 144 else 0) ||| (if s14 then 64 else 0) ||| (if s12 then 4608 else 0)
  SixGrade.parallelFees v0 v1 v2 v3 v4 v5
def positions : Nat → List Nat
  | 0 => [28, 21, 35, 152, 155, 151]
  | 1 => [0, 21, 49, 156, 150, 154]
  | 2 => [7, 42, 49, 156, 150, 151]
  | 3 => [14, 0, 35, 152, 155, 150]
  | 4 => [56, 28, 35, 155, 152, 156]
  | 5 => [0, 7, 21, 151, 152, 150]
  | 6 => [35, 28, 56, 156, 153, 155]
  | 7 => [56, 28, 35, 155, 154, 156]
  | 8 => [49, 0, 21, 154, 156, 150]
  | 9 => [42, 7, 49, 150, 156, 153]
  | 10 => [49, 7, 42, 151, 156, 150]
  | 11 => [21, 0, 49, 150, 156, 154]
  | 12 => [42, 7, 14, 150, 156, 153]
  | 13 => [14, 7, 28, 151, 155, 150]
  | 14 => [0, 7, 21, 153, 152, 150]
  | 15 => [7, 0, 42, 154, 152, 150]
  | _ => []
def guard := SixGrade.ranked grade positions
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : Safe guard := SixGrade.rankedSafe _ _ (by decide +kernel)
end SixTier22
namespace SixTier22Batch0
open CertPieces
open BaseCircuit SixMonotone Dec01OrderedSplit
def b0 : Branch := ⟨cutNode SixTier22.guard 8 0,kidsBinRoot false 3 SixPat22.ws0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j0 : Piece b0 0 23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j23 : Piece b0 23 10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j33 : Piece b0 33 14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j47 : Piece b0 47 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e0 : Tail b0 52 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0 : Tail b0 0 := (addAt b0 0 23 23 rfl p0j0 (addAt b0 23 10 33 rfl p0j23 (addAt b0 33 14 47 rfl p0j33 (addAt b0 47 5 52 rfl p0j47 e0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : cutRoot SixTier22.guard 8 0 3 SixPat22.ws0 = false := fromRoot SixTier22.guard 8 3 SixPat22.ws0 b0 rfl (by decide) a0
end SixTier22Batch0
namespace SixTier22
open BaseCircuit SixMonotone
theorem no0 : cutRoot guard 8 0 3 SixPat22.ws0 = false := SixTier22Batch0.result
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ SixPat22.inputs.sublists, (decide (ws.length ≤ 10) && cutFull false ws) = true → cutRoot guard 8 0 (10-ws.length) ws = false := by
  intro ws hw h
  have z := SixPat22.classified ws hw h
  simp only [SixPat22.legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixTier22
namespace SixSlimRule34
open SixRule34
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 10 := by
  apply monoCutLower SixTier22.guard SixTier22.safe (rs := samples) (inp := SixPat22.inputs) (k := 8)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat22.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixTier22.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 10 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixSlimRule34
namespace SixRule35
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 8 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat13.inputs) (k := 6)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat13.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat13.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 8 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule35
namespace SixSlimRule36
open SixRule36
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 11 := by
  apply monoCutLower SixTier11.guard SixTier11.safe (rs := samples) (inp := SixPat11.inputs) (k := 9)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat11.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixTier11.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 11 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixSlimRule36
namespace SixPat24
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x33333333333 <<< 256) ||| (0x3333333333333333 <<< 192) ||| (0x333333333300000f <<< 128) ||| (0xf0000000f <<< 64) ||| 0xf0000000f
def x1 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x88888888888f0f00 <<< 128) ||| (0xf0f00000f0f00 <<< 64) ||| 0xf0f00000f0f00
def x2 : Nat := (0x44444444444 <<< 256) ||| (0x4444444444444444 <<< 192) ||| (0x444444444470f0f0 <<< 128) ||| (0xf0f0f000f0f0f0 <<< 64) ||| 0xf0f0f000f0f0f0
def x3 : Nat := (0x88888888888 <<< 256) ||| (0x8888888888888888 <<< 192) ||| (0x88888888888000ff <<< 128) ||| (0xf0000ff0f0000ff <<< 64) ||| 0xf0000ff0f0000ff
def x4 : Nat := (0x11111111111 <<< 256) ||| (0x1111111111111111 <<< 192) ||| (0x111111111100ff00 <<< 128) ||| (0xf000ff00f000ff00 <<< 64) ||| 0xf000ff00f000ff00
def x5 : Nat := (0x22222222222 <<< 256) ||| (0x2222222222222222 <<< 192) ||| (0x22222222223f0000 <<< 128) ||| (0xffff0000ffff0000 <<< 64) ||| 0xffff0000ffff0000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 9) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
open BaseCircuit Dec01Guarded CertPieces
def q0b0 : Branch := ⟨guarded_node 7 0,kidsBinRoot false 3 ws0⟩
def q0v1 : Nat := x0 &&& x3
def q0w1 : List Nat := [q0v1,x3,x1,x2,x4,x5]
def q0b1 : Branch := ⟨guarded_node 6 0,kidsBin false 2 q0w1⟩
theorem q0p0a0 : Piece q0b0 0 3 := by decide +kernel
theorem q0p0a3 : Piece q0b0 3 1 := by decide +kernel
theorem q0p1a0 : Piece q0b1 0 26 := by decide +kernel
theorem q0p1a26 : Piece q0b1 26 9 := by decide +kernel
theorem q0e1 : Tail q0b1 35 := by decide +kernel
theorem q0r1 : guarded_node 7 0 2 q0w1 = false := signedNode 6 7 2 q0w1 q0b1 rfl rfl (by decide) (stitch q0b1 0 [(26,26),(9,35)] ⟨rfl,q0p1a0,rfl,q0p1a26,q0e1⟩)
theorem q0p0a4 : Piece q0b0 4 1 := select q0b0 4 2 q0w1 (by decide +kernel) (viewStep (guarded_node 7 0) q0b0.step rfl 2 q0w1 q0r1)
theorem q0p0a5 : Piece q0b0 5 3 := by decide +kernel
theorem q0p0a8 : Piece q0b0 8 2 := by decide +kernel
theorem q0p0a10 : Piece q0b0 10 1 := by decide +kernel
theorem q0p0a11 : Piece q0b0 11 2 := by decide +kernel
theorem q0p0a13 : Piece q0b0 13 4 := by decide +kernel
theorem q0p0a17 : Piece q0b0 17 1 := by decide +kernel
theorem q0p0a18 : Piece q0b0 18 1 := by decide +kernel
theorem q0p0a19 : Piece q0b0 19 4 := by decide +kernel
theorem q0p0a23 : Piece q0b0 23 2 := by decide +kernel
theorem q0p0a25 : Piece q0b0 25 2 := by decide +kernel
theorem q0p0a27 : Piece q0b0 27 2 := by decide +kernel
theorem q0p0a29 : Piece q0b0 29 3 := by decide +kernel
theorem q0p0a32 : Piece q0b0 32 1 := by decide +kernel
theorem q0p0a33 : Piece q0b0 33 1 := by decide +kernel
theorem q0e0 : Tail q0b0 34 := by decide +kernel
theorem no0 : guarded_root 7 0 3 ws0 = false := signedRoot 7 3 ws0 q0b0 rfl (by decide) (stitch q0b0 0 [(3,3),(1,4),(1,5),(3,8),(2,10),(1,11),(2,13),(4,17),(1,18),(1,19),(4,23),(2,25),(2,27),(2,29),(3,32),(1,33),(1,34)] ⟨rfl,q0p0a0,rfl,q0p0a3,rfl,q0p0a4,rfl,q0p0a5,rfl,q0p0a8,rfl,q0p0a10,rfl,q0p0a11,rfl,q0p0a13,rfl,q0p0a17,rfl,q0p0a18,rfl,q0p0a19,rfl,q0p0a23,rfl,q0p0a25,rfl,q0p0a27,rfl,q0p0a29,rfl,q0p0a32,rfl,q0p0a33,q0e0⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 9) && cutFull false ws) = true → guarded_root 7 0 (9-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixPat24
namespace SixRule38
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 9 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat24.inputs) (k := 7)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat24.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat24.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 9 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule38
namespace SixPat25
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x44891224489 <<< 256) ||| (0x1224489122448912 <<< 192) ||| (0x2448912244800000 <<< 128) ||| (0x3fff00000000003f <<< 64) ||| 0xff00000000003fff
def x1 : Nat := (0xa142850a14 <<< 256) ||| (0x2850a142850a1428 <<< 192) ||| (0x50a142850a00001f <<< 128) ||| (0xc07f000000001fc0 <<< 64) ||| 0x7f000000001fc07f
def x2 : Nat := (0x3060c183060 <<< 256) ||| (0xc183060c183060c1 <<< 192) ||| (0x83060c1830400fe0 <<< 128) ||| (0x3f800000000fe03f <<< 64) ||| 0x800000000fe03f80
def x3 : Nat := (0xa142850a142 <<< 256) ||| (0x850a142850a14285 <<< 192) ||| (0xa142850a178001f <<< 128) ||| (0xc0000003f8001fc0 <<< 64) ||| 0x3f8001fc000
def x4 : Nat := (0xc183060c183 <<< 256) ||| (0x60c183060c18306 <<< 192) ||| (0xc183060c187f000 <<< 128) ||| (0x1fc07f00000 <<< 64) ||| 0x1fc07f0000000
def x5 : Nat := (0x2040810204 <<< 256) ||| (0x810204081020408 <<< 192) ||| (0x102040810207ffe0 <<< 128) ||| (0xfe0007ffe000 <<< 64) ||| 0xfe0007ffe00000
def x6 : Nat := (0x1c3870e1c38 <<< 256) ||| (0x70e1c3870e1c3870 <<< 192) ||| (0xe1c3870e1c380000 <<< 128) ||| (0xfffff8000000 <<< 64) ||| 0xfffff800000000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 10) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
open BaseCircuit Dec01Guarded CertPieces
def q0b0 : Branch := ⟨guarded_node 8 0,kidsBinRoot false 3 ws0⟩
theorem q0p0a0 : Piece q0b0 0 4 := by decide +kernel
theorem q0p0a4 : Piece q0b0 4 8 := by decide +kernel
theorem q0p0a12 : Piece q0b0 12 5 := by decide +kernel
theorem q0p0a17 : Piece q0b0 17 5 := by decide +kernel
theorem q0p0a22 : Piece q0b0 22 9 := by decide +kernel
theorem q0p0a31 : Piece q0b0 31 5 := by decide +kernel
theorem q0p0a36 : Piece q0b0 36 5 := by decide +kernel
theorem q0p0a41 : Piece q0b0 41 1 := by decide +kernel
theorem q0e0 : Tail q0b0 42 := by decide +kernel
theorem no0 : guarded_root 8 0 3 ws0 = false := signedRoot 8 3 ws0 q0b0 rfl (by decide) (stitch q0b0 0 [(4,4),(8,12),(5,17),(5,22),(9,31),(5,36),(5,41),(1,42)] ⟨rfl,q0p0a0,rfl,q0p0a4,rfl,q0p0a12,rfl,q0p0a17,rfl,q0p0a22,rfl,q0p0a31,rfl,q0p0a36,rfl,q0p0a41,q0e0⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 10) && cutFull false ws) = true → guarded_root 8 0 (10-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixPat25
namespace SixRule39
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 10 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat25.inputs) (k := 8)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat25.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat25.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 10 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule39
namespace SixPat20
open BaseCircuit Dec01Guarded
def x0 : Nat := (0x24924924924 <<< 256) ||| (0x9249249249249249 <<< 192) ||| (0x2492492492470381 <<< 128) ||| (0xc0e070381c0e0703 <<< 64) ||| 0x81c0e070381c0e07
def x1 : Nat := (0x24924924924 <<< 256) ||| (0x9249249249249249 <<< 192) ||| (0x2492492492781c0e <<< 128) ||| (0x70381c0e070381c <<< 64) ||| 0xe070381c0e07038
def x2 : Nat := (0x49249249249 <<< 256) ||| (0x2492492492492492 <<< 192) ||| (0x492492492487e3f1 <<< 128) ||| (0xf8fc7e3f1f8fc7e3 <<< 64) ||| 0xf1f8fc7e3f1f8fc7
def x3 : Nat := (0x92492492492 <<< 256) ||| (0x4924924924924924 <<< 192) ||| (0x924924924938fc7e <<< 128) ||| (0x3f1f8fc7e3f1f8fc <<< 64) ||| 0x7e3f1f8fc7e3f1f8
def inputs : List Nat := [x0, x1, x2, x3]
def ws0 : List Nat := [x0, x1, x2, x3]
def legalRoots : List (List Nat) := [ws0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 4) && cutFull false ws) = true → ws ∈ legalRoots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 2 0 0 ws0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, (decide (ws.length ≤ 4) && cutFull false ws) = true → guarded_root 2 0 (4-ws.length) ws = false := by
  intro ws hw h
  have z := classified ws hw h
  simp only [legalRoots,List.mem_cons,List.not_mem_nil,or_false] at z
  subst ws
  exact no0
end SixPat20
namespace SixRule44
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 4 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat20.inputs) (k := 2)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat20.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat20.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 4 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule44
namespace SixRule49
open BaseCircuit SixPrice SixMonotone ColourReflection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : MLower d rs fullM 4 := by
  apply monoGuardedLower (rs := samples) (inp := SixPat20.inputs) (k := 2)
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : SixPat20.inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact SixPat20.noSmall
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : rule.Valid := standardValid rule d rs 4 rfl (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) bound
end SixRule49
namespace SixFineFinish
open SixFine
open SixMonotone SixPrice ColourReflection BaseCircuit
theorem ruleValid (i : Nat) (r : Rule) (h : ruleFor i = some r) : r.Valid := by
  unfold ruleFor at h
  split at h
  · cases h
    exact SixSlimRule0.valid
  · cases h
    exact SixRule1.valid
  · cases h
    exact SixSlimRule2.valid
  · cases h
    exact SixRule3.valid
  · cases h
    exact SixRule4.valid
  · cases h
    exact SixRule5.valid
  · cases h
    exact SixRule6.valid
  · cases h
    exact SixRule7.valid
  · cases h
    exact SixRule8.valid
  · cases h
    exact SixRule9.valid
  · cases h
    exact SixRule10.valid
  · cases h
    exact SixRule11.valid
  · cases h
    exact SixRule12.valid
  · cases h
    exact SixRule13.valid
  · cases h
    exact SixRule14.valid
  · cases h
    exact SixSlimRule15.valid
  · cases h
    exact SixSlimRule16.valid
  · cases h
    exact SixSlimRule17.valid
  · cases h
    exact SixSlimRule18.valid
  · cases h
    exact SixRule19.valid
  · cases h
    exact SixSlimRule20.valid
  · cases h
    exact SixRule21.valid
  · cases h
    exact SixRule22.valid
  · cases h
    exact SixRule23.valid
  · cases h
    exact SixRule24.valid
  · cases h
    exact SixRule25.valid
  · cases h
    exact SixRule26.valid
  · cases h
    exact SixRule27.valid
  · cases h
    exact SixSlimRule28.valid
  · cases h
    exact SixRule29.valid
  · cases h
    exact SixRule32.valid
  · cases h
    exact SixSlimRule34.valid
  · cases h
    exact SixRule35.valid
  · cases h
    exact SixSlimRule36.valid
  · cases h
    exact SixRule38.valid
  · cases h
    exact SixRule39.valid
  · cases h
    exact SixRule44.valid
  · cases h
    exact SixRule49.valid
  · contradiction
theorem priceSound : Safe priceGuard := by
  intro s cap ws small run
  simp only [priceGuard]
  split
  · split
    · rename_i r hr
      exact SixReceipt.safe _ (ruleValid _ _ hr) _ small run
    · rfl
  · rfl
theorem safe : Safe SixFine.guard := by
  intro s cap ws small run
  change (SixFine.weightGuard cap ws || SixFine.priceGuard cap ws) = false
  simp only [SixFine.weightSound small run,priceSound small run,Bool.false_or]
end SixFineFinish
namespace SixFineBatch
open CertPieces
open BaseCircuit SixMonotone Dec01OrderedSplit
def z0 : Nat := SixFine.x0 ||| SixFine.x3
def z1 : Nat := SixFine.x0 ||| SixFine.x8
def z2 : Nat := SixFine.x2 ||| SixFine.x7
def z3 : Nat := SixFine.x1 ||| SixFine.x6
def z4 : Nat := SixFine.x2 ||| SixFine.x3
def z5 : Nat := SixFine.x3 ||| SixFine.x5
def z6 : Nat := SixFine.x3 &&& SixFine.x6
def z7 : Nat := SixFine.x3 ||| SixFine.x6
def z8 : Nat := SixFine.x4 ||| SixFine.x7
def z9 : Nat := SixFine.x4 ||| SixFine.x8
def b0 : Branch := ⟨cutNode SixFine.guard 11 0,kidsBinRoot false 4 SixFine.inputs⟩
def w1 : List Nat := [z0,SixFine.x0,SixFine.x3,SixFine.x1,SixFine.x2,SixFine.x4,SixFine.x5,SixFine.x6,SixFine.x7,SixFine.x8]
def b1 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 2 w1⟩
def w2 : List Nat := [z0,SixFine.x3,SixFine.x1,SixFine.x2,SixFine.x4,SixFine.x5,SixFine.x6,SixFine.x7,SixFine.x8]
def b2 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 3 w2⟩
def w3 : List Nat := [z1,SixFine.x8,SixFine.x1,SixFine.x2,SixFine.x3,SixFine.x4,SixFine.x5,SixFine.x6,SixFine.x7]
def b3 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 3 w3⟩
def w4 : List Nat := [z1,SixFine.x0,SixFine.x1,SixFine.x2,SixFine.x3,SixFine.x4,SixFine.x5,SixFine.x6,SixFine.x7]
def b4 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 3 w4⟩
def w5 : List Nat := [z1,SixFine.x1,SixFine.x2,SixFine.x3,SixFine.x4,SixFine.x5,SixFine.x6,SixFine.x7]
def b5 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 4 w5⟩
def w6 : List Nat := [z2,z1,SixFine.x1,SixFine.x3,SixFine.x4,SixFine.x5,SixFine.x6]
def b6 : Branch := ⟨cutNode SixFine.guard 9 0,kidsBin false 4 w6⟩
def w7 : List Nat := [z3,SixFine.x6,SixFine.x0,SixFine.x2,SixFine.x3,SixFine.x4,SixFine.x5,SixFine.x7,SixFine.x8]
def b7 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 3 w7⟩
def w8 : List Nat := [z3,SixFine.x0,SixFine.x2,SixFine.x3,SixFine.x4,SixFine.x5,SixFine.x7,SixFine.x8]
def b8 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 4 w8⟩
def w9 : List Nat := [z4,SixFine.x3,SixFine.x0,SixFine.x1,SixFine.x4,SixFine.x5,SixFine.x6,SixFine.x7,SixFine.x8]
def b9 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 3 w9⟩
def w10 : List Nat := [z2,SixFine.x7,SixFine.x0,SixFine.x1,SixFine.x3,SixFine.x4,SixFine.x5,SixFine.x6,SixFine.x8]
def b10 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 3 w10⟩
def w11 : List Nat := [z2,SixFine.x0,SixFine.x1,SixFine.x3,SixFine.x4,SixFine.x5,SixFine.x6,SixFine.x8]
def b11 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 4 w11⟩
def w12 : List Nat := [z5,SixFine.x0,SixFine.x1,SixFine.x2,SixFine.x4,SixFine.x6,SixFine.x7,SixFine.x8]
def b12 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 4 w12⟩
def w13 : List Nat := [z6,SixFine.x3,SixFine.x6,SixFine.x0,SixFine.x1,SixFine.x2,SixFine.x4,SixFine.x5,SixFine.x7,SixFine.x8]
def b13 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 2 w13⟩
def w14 : List Nat := [z7,SixFine.x3,SixFine.x6,SixFine.x0,SixFine.x1,SixFine.x2,SixFine.x4,SixFine.x5,SixFine.x7,SixFine.x8]
def b14 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 2 w14⟩
def w15 : List Nat := [z8,SixFine.x7,SixFine.x0,SixFine.x1,SixFine.x2,SixFine.x3,SixFine.x5,SixFine.x6,SixFine.x8]
def b15 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 3 w15⟩
def w16 : List Nat := [z9,SixFine.x8,SixFine.x0,SixFine.x1,SixFine.x2,SixFine.x3,SixFine.x5,SixFine.x6,SixFine.x7]
def b16 : Branch := ⟨cutNode SixFine.guard 10 0,kidsBin false 3 w16⟩
def w17 : List Nat := [z1,z9,SixFine.x1,SixFine.x2,SixFine.x3,SixFine.x5,SixFine.x6,SixFine.x7]
def b17 : Branch := ⟨cutNode SixFine.guard 9 0,kidsBin false 3 w17⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j0 : Piece b0 0 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j4 : Piece b0 4 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j9 : Piece b0 9 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j10 : Piece b0 10 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j11 : Piece b0 11 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j14 : Piece b0 14 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j15 : Piece b0 15 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j19 : Piece b0 19 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j27 : Piece b0 27 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j29 : Piece b0 29 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j31 : Piece b0 31 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j33 : Piece b0 33 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j34 : Piece b0 34 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j35 : Piece b0 35 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j36 : Piece b0 36 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j37 : Piece b0 37 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j39 : Piece b0 39 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j44 : Piece b0 44 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j45 : Piece b0 45 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j46 : Piece b0 46 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j48 : Piece b0 48 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j50 : Piece b0 50 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j52 : Piece b0 52 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j53 : Piece b0 53 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j58 : Piece b0 58 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j62 : Piece b0 62 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j63 : Piece b0 63 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j64 : Piece b0 64 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j65 : Piece b0 65 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j74 : Piece b0 74 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j79 : Piece b0 79 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j82 : Piece b0 82 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j83 : Piece b0 83 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j0 : Piece b1 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j24 : Piece b1 24 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1j48 : Piece b1 48 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e1 : Tail b1 72 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1 : Tail b1 0 := (addAt b1 0 24 24 rfl p1j0 (addAt b1 24 24 48 rfl p1j24 (addAt b1 48 24 72 rfl p1j48 e1)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r1 : cutNode SixFine.guard 11 0 2 w1 = false := fromNode SixFine.guard 10 11 2 w1 b1 rfl rfl (by decide) a1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j0 : Piece b2 0 20 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j20 : Piece b2 20 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j25 : Piece b2 25 17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j42 : Piece b2 42 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p2j48 : Piece b2 48 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e2 : Tail b2 55 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2 : Tail b2 0 := (addAt b2 0 20 20 rfl p2j0 (addAt b2 20 5 25 rfl p2j20 (addAt b2 25 17 42 rfl p2j25 (addAt b2 42 6 48 rfl p2j42 (addAt b2 48 7 55 rfl p2j48 e2)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r2 : cutNode SixFine.guard 11 0 3 w2 = false := fromNode SixFine.guard 10 11 3 w2 b2 rfl rfl (by decide) a2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j0 : Piece b3 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j24 : Piece b3 24 19 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j43 : Piece b3 43 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p3j49 : Piece b3 49 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e3 : Tail b3 55 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3 : Tail b3 0 := (addAt b3 0 24 24 rfl p3j0 (addAt b3 24 19 43 rfl p3j24 (addAt b3 43 6 49 rfl p3j43 (addAt b3 49 6 55 rfl p3j49 e3))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r3 : cutNode SixFine.guard 11 0 3 w3 = false := fromNode SixFine.guard 10 11 3 w3 b3 rfl rfl (by decide) a3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j0 : Piece b4 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j24 : Piece b4 24 15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j39 : Piece b4 39 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j46 : Piece b4 46 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p4j47 : Piece b4 47 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e4 : Tail b4 54 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a4 : Tail b4 0 := (addAt b4 0 24 24 rfl p4j0 (addAt b4 24 15 39 rfl p4j24 (addAt b4 39 7 46 rfl p4j39 (addAt b4 46 1 47 rfl p4j46 (addAt b4 47 7 54 rfl p4j47 e4)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4 : cutNode SixFine.guard 11 0 3 w4 = false := fromNode SixFine.guard 10 11 3 w4 b4 rfl rfl (by decide) a4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j0 : Piece b5 0 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j7 : Piece b5 7 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j11 : Piece b5 11 10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j21 : Piece b5 21 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j23 : Piece b5 23 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j26 : Piece b5 26 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j35 : Piece b5 35 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p6j0 : Piece b6 0 20 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p6j20 : Piece b6 20 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e6 : Tail b6 28 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a6 : Tail b6 0 := (addAt b6 0 20 20 rfl p6j0 (addAt b6 20 8 28 rfl p6j20 e6))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r6 : cutNode SixFine.guard 10 0 4 w6 = false := fromNode SixFine.guard 9 10 4 w6 b6 rfl rfl (by decide) a6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p5j34 : Piece b5 34 1 := select b5 34 4 w6 (by decide +kernel) (viewStep (cutNode SixFine.guard 10 0) b5.step rfl 4 w6 r6)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e5 : Tail b5 41 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a5 : Tail b5 0 := (addAt b5 0 7 7 rfl p5j0 (addAt b5 7 4 11 rfl p5j7 (addAt b5 11 10 21 rfl p5j11 (addAt b5 21 2 23 rfl p5j21 (addAt b5 23 3 26 rfl p5j23 (addAt b5 26 8 34 rfl p5j26 (addAt b5 34 1 35 rfl p5j34 (addAt b5 35 6 41 rfl p5j35 e5))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r5 : cutNode SixFine.guard 11 0 4 w5 = false := fromNode SixFine.guard 10 11 4 w5 b5 rfl rfl (by decide) a5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p7j0 : Piece b7 0 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p7j12 : Piece b7 12 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e7 : Tail b7 18 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a7 : Tail b7 0 := (addAt b7 0 12 12 rfl p7j0 (addAt b7 12 6 18 rfl p7j12 e7))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r7 : cutNode SixFine.guard 11 0 3 w7 = false := fromNode SixFine.guard 10 11 3 w7 b7 rfl rfl (by decide) a7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p8j0 : Piece b8 0 11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p8j11 : Piece b8 11 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e8 : Tail b8 15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a8 : Tail b8 0 := (addAt b8 0 11 11 rfl p8j0 (addAt b8 11 4 15 rfl p8j11 e8))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r8 : cutNode SixFine.guard 11 0 4 w8 = false := fromNode SixFine.guard 10 11 4 w8 b8 rfl rfl (by decide) a8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p9j0 : Piece b9 0 22 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p9j22 : Piece b9 22 14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p9j36 : Piece b9 36 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e9 : Tail b9 44 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a9 : Tail b9 0 := (addAt b9 0 22 22 rfl p9j0 (addAt b9 22 14 36 rfl p9j22 (addAt b9 36 8 44 rfl p9j36 e9)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r9 : cutNode SixFine.guard 11 0 3 w9 = false := fromNode SixFine.guard 10 11 3 w9 b9 rfl rfl (by decide) a9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p10j0 : Piece b10 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p10j24 : Piece b10 24 21 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e10 : Tail b10 45 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a10 : Tail b10 0 := (addAt b10 0 24 24 rfl p10j0 (addAt b10 24 21 45 rfl p10j24 e10))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r10 : cutNode SixFine.guard 11 0 3 w10 = false := fromNode SixFine.guard 10 11 3 w10 b10 rfl rfl (by decide) a10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p11j0 : Piece b11 0 9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p11j9 : Piece b11 9 9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p11j18 : Piece b11 18 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p11j25 : Piece b11 25 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p11j26 : Piece b11 26 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e11 : Tail b11 33 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a11 : Tail b11 0 := (addAt b11 0 9 9 rfl p11j0 (addAt b11 9 9 18 rfl p11j9 (addAt b11 18 7 25 rfl p11j18 (addAt b11 25 1 26 rfl p11j25 (addAt b11 26 7 33 rfl p11j26 e11)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r11 : cutNode SixFine.guard 11 0 4 w11 = false := fromNode SixFine.guard 10 11 4 w11 b11 rfl rfl (by decide) a11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p12j0 : Piece b12 0 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p12j5 : Piece b12 5 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p12j8 : Piece b12 8 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p12j13 : Piece b12 13 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p12j21 : Piece b12 21 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e12 : Tail b12 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a12 : Tail b12 0 := (addAt b12 0 5 5 rfl p12j0 (addAt b12 5 3 8 rfl p12j5 (addAt b12 8 5 13 rfl p12j8 (addAt b12 13 8 21 rfl p12j13 (addAt b12 21 3 24 rfl p12j21 e12)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r12 : cutNode SixFine.guard 11 0 4 w12 = false := fromNode SixFine.guard 10 11 4 w12 b12 rfl rfl (by decide) a12
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p13j0 : Piece b13 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p13j24 : Piece b13 24 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p13j48 : Piece b13 48 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p13j72 : Piece b13 72 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p13j96 : Piece b13 96 17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e13 : Tail b13 113 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a13 : Tail b13 0 := (addAt b13 0 24 24 rfl p13j0 (addAt b13 24 24 48 rfl p13j24 (addAt b13 48 24 72 rfl p13j48 (addAt b13 72 24 96 rfl p13j72 (addAt b13 96 17 113 rfl p13j96 e13)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r13 : cutNode SixFine.guard 11 0 2 w13 = false := fromNode SixFine.guard 10 11 2 w13 b13 rfl rfl (by decide) a13
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p14j0 : Piece b14 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p14j24 : Piece b14 24 23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p14j47 : Piece b14 47 23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p14j70 : Piece b14 70 17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p14j87 : Piece b14 87 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e14 : Tail b14 92 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a14 : Tail b14 0 := (addAt b14 0 24 24 rfl p14j0 (addAt b14 24 23 47 rfl p14j24 (addAt b14 47 23 70 rfl p14j47 (addAt b14 70 17 87 rfl p14j70 (addAt b14 87 5 92 rfl p14j87 e14)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r14 : cutNode SixFine.guard 11 0 2 w14 = false := fromNode SixFine.guard 10 11 2 w14 b14 rfl rfl (by decide) a14
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p15j0 : Piece b15 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p15j24 : Piece b15 24 16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p15j40 : Piece b15 40 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p15j46 : Piece b15 46 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p15j58 : Piece b15 58 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p15j61 : Piece b15 61 9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p15j70 : Piece b15 70 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p15j74 : Piece b15 74 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e15 : Tail b15 77 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a15 : Tail b15 0 := (addAt b15 0 24 24 rfl p15j0 (addAt b15 24 16 40 rfl p15j24 (addAt b15 40 6 46 rfl p15j40 (addAt b15 46 12 58 rfl p15j46 (addAt b15 58 3 61 rfl p15j58 (addAt b15 61 9 70 rfl p15j61 (addAt b15 70 4 74 rfl p15j70 (addAt b15 74 3 77 rfl p15j74 e15))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r15 : cutNode SixFine.guard 11 0 3 w15 = false := fromNode SixFine.guard 10 11 3 w15 b15 rfl rfl (by decide) a15
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p16j0 : Piece b16 0 17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p16j17 : Piece b16 17 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p16j20 : Piece b16 20 13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p16j33 : Piece b16 33 16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p16j49 : Piece b16 49 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p16j55 : Piece b16 55 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p16j60 : Piece b16 60 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p16j66 : Piece b16 66 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p16j70 : Piece b16 70 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p17j0 : Piece b17 0 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p17j24 : Piece b17 24 21 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p17j45 : Piece b17 45 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e17 : Tail b17 49 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a17 : Tail b17 0 := (addAt b17 0 24 24 rfl p17j0 (addAt b17 24 21 45 rfl p17j24 (addAt b17 45 4 49 rfl p17j45 e17)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r17 : cutNode SixFine.guard 10 0 3 w17 = false := fromNode SixFine.guard 9 10 3 w17 b17 rfl rfl (by decide) a17
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p16j19 : Piece b16 19 1 := select b16 19 3 w17 (by decide +kernel) (viewStep (cutNode SixFine.guard 10 0) b16.step rfl 3 w17 r17)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e16 : Tail b16 72 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a16 : Tail b16 0 := (addAt b16 0 17 17 rfl p16j0 (addAt b16 17 2 19 rfl p16j17 (addAt b16 19 1 20 rfl p16j19 (addAt b16 20 13 33 rfl p16j20 (addAt b16 33 16 49 rfl p16j33 (addAt b16 49 6 55 rfl p16j49 (addAt b16 55 5 60 rfl p16j55 (addAt b16 60 6 66 rfl p16j60 (addAt b16 66 4 70 rfl p16j66 (addAt b16 70 2 72 rfl p16j70 e16))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r16 : cutNode SixFine.guard 11 0 3 w16 = false := fromNode SixFine.guard 10 11 3 w16 b16 rfl rfl (by decide) a16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j2 : Piece b0 2 1 := select b0 2 2 w1 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 2 w1 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j3 : Piece b0 3 1 := select b0 3 3 w2 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 3 w2 r2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j16 : Piece b0 16 1 := select b0 16 3 w3 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 3 w3 r3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j17 : Piece b0 17 1 := select b0 17 3 w4 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 3 w4 r4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j18 : Piece b0 18 1 := select b0 18 4 w5 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 4 w5 r5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j30 : Piece b0 30 1 := select b0 30 3 w7 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 3 w7 r7)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j32 : Piece b0 32 1 := select b0 32 4 w8 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 4 w8 r8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j38 : Piece b0 38 1 := select b0 38 3 w9 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 3 w9 r9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j49 : Piece b0 49 1 := select b0 49 3 w10 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 3 w10 r10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j51 : Piece b0 51 1 := select b0 51 4 w11 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 4 w11 r11)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j59 : Piece b0 59 1 := select b0 59 4 w12 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 4 w12 r12)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j60 : Piece b0 60 1 := select b0 60 2 w13 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 2 w13 r13)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j61 : Piece b0 61 1 := select b0 61 2 w14 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 2 w14 r14)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j73 : Piece b0 73 1 := select b0 73 3 w15 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 3 w15 r15)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p0j78 : Piece b0 78 1 := select b0 78 3 w16 (by decide +kernel) (viewStep (cutNode SixFine.guard 11 0) b0.step rfl 3 w16 r16)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e0 : Tail b0 88 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0 : Tail b0 0 := (addAt b0 0 2 2 rfl p0j0 (addAt b0 2 1 3 rfl p0j2 (addAt b0 3 1 4 rfl p0j3 (addAt b0 4 5 9 rfl p0j4 (addAt b0 9 1 10 rfl p0j9 (addAt b0 10 1 11 rfl p0j10 (addAt b0 11 3 14 rfl p0j11 (addAt b0 14 1 15 rfl p0j14 (addAt b0 15 1 16 rfl p0j15 (addAt b0 16 1 17 rfl p0j16 (addAt b0 17 1 18 rfl p0j17 (addAt b0 18 1 19 rfl p0j18 (addAt b0 19 8 27 rfl p0j19 (addAt b0 27 2 29 rfl p0j27 (addAt b0 29 1 30 rfl p0j29 (addAt b0 30 1 31 rfl p0j30 (addAt b0 31 1 32 rfl p0j31 (addAt b0 32 1 33 rfl p0j32 (addAt b0 33 1 34 rfl p0j33 (addAt b0 34 1 35 rfl p0j34 (addAt b0 35 1 36 rfl p0j35 (addAt b0 36 1 37 rfl p0j36 (addAt b0 37 1 38 rfl p0j37 (addAt b0 38 1 39 rfl p0j38 (addAt b0 39 5 44 rfl p0j39 (addAt b0 44 1 45 rfl p0j44 (addAt b0 45 1 46 rfl p0j45 (addAt b0 46 2 48 rfl p0j46 (addAt b0 48 1 49 rfl p0j48 (addAt b0 49 1 50 rfl p0j49 (addAt b0 50 1 51 rfl p0j50 (addAt b0 51 1 52 rfl p0j51 (addAt b0 52 1 53 rfl p0j52 (addAt b0 53 5 58 rfl p0j53 (addAt b0 58 1 59 rfl p0j58 (addAt b0 59 1 60 rfl p0j59 (addAt b0 60 1 61 rfl p0j60 (addAt b0 61 1 62 rfl p0j61 (addAt b0 62 1 63 rfl p0j62 (addAt b0 63 1 64 rfl p0j63 (addAt b0 64 1 65 rfl p0j64 (addAt b0 65 8 73 rfl p0j65 (addAt b0 73 1 74 rfl p0j73 (addAt b0 74 4 78 rfl p0j74 (addAt b0 78 1 79 rfl p0j78 (addAt b0 79 3 82 rfl p0j79 (addAt b0 82 1 83 rfl p0j82 (addAt b0 83 5 88 rfl p0j83 e0))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : cutRoot SixFine.guard 11 0 4 SixFine.inputs = false := fromRoot SixFine.guard 11 4 SixFine.inputs b0 rfl (by decide) a0
end SixFineBatch
namespace SixFineFinish
theorem exactMinimum : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8400896020 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8400896020 (6 * i.val + j.val)) C →
  15 ≤ C.size) := SixFine.answerIf _ safe SixFineBatch.result
end SixFineFinish
end PEqualNP.Outside.V_meta_124299__k15_aux
theorem PEqualNP.Outside.V_meta_124299__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8400896020 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8400896020 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  exact PEqualNP.Outside.V_meta_124299__k15_aux.SixFineFinish.exactMinimum

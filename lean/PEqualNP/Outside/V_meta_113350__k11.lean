import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113350__k11

namespace Elimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

open PEqualNP.CircuitLowerBounds

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

open PEqualNP.CircuitLowerBounds

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end Elimination

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

namespace Live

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

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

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

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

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

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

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

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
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
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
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
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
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

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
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
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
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
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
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
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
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

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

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

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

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

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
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
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

end Live

open Live

namespace Bridge4

def E (w : Nat) : Nat := w * (2 ^ 16 + 1) * (2 ^ 32 + 1) * (2 ^ 64 + 1) * (2 ^ 128 + 1)

def xs : List Nat := [E 0xaaaa, E 0xcccc, E 0xf0f0, E 0xff00]

def pt (r : Nat) : Fin 4 → Bool := fun i => r.testBit i.val

theorem xs_bits : ∀ r : Fin 256, xs.map (·.testBit r.val) = List.ofFn (pt r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 4 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt r.val))
    (hlow : Lower mask256 xs T lb) :
    ∀ t : ℕ, HasCircuitSize 4 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs, Avail mask256 xs v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs hfan 0 xs xs rfl hsup0
  have hout : (execN C.gates xs).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt r))).getD C.output false = f (pt r) := hev (pt r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end Bridge4

namespace Bridge5

def E (w : Nat) : Nat := w * (2 ^ 32 + 1) * (2 ^ 64 + 1) * (2 ^ 128 + 1)

def xs : List Nat := [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000]

def pt (r : Nat) : Fin 5 → Bool := fun i => r.testBit i.val

theorem xs_bits : ∀ r : Fin 256, xs.map (·.testBit r.val) = List.ofFn (pt r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 5 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt r.val))
    (hlow : Lower mask256 xs T lb) :
    ∀ t : ℕ, HasCircuitSize 5 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs, Avail mask256 xs v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs hfan 0 xs xs rfl hsup0
  have hout : (execN C.gates xs).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt r))).getD C.output false = f (pt r) := hev (pt r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end Bridge5

namespace Bridge6

def E (w : Nat) : Nat := w * (2 ^ 64 + 1) * (2 ^ 128 + 1)

def xs : List Nat := [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]

def pt (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem xs_bits : ∀ r : Fin 256, xs.map (·.testBit r.val) = List.ofFn (pt r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt r.val))
    (hlow : Lower mask256 xs T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs, Avail mask256 xs v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs hfan 0 xs xs rfl hsup0
  have hout : (execN C.gates xs).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt r))).getD C.output false = f (pt r) := hev (pt r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end Bridge6

namespace Leaf4_fec0_5

open Bridge4

def pairs : List (Nat × Nat) := [(3, 9), (8, 12), (4, 6), (2, 10), (3, 6), (5, 12), (8, 9), (5, 6), (8, 10)]

def dom : Nat := mask256

def threshold : Nat := E 0xfec0

def target : Nat := threshold &&& dom

def inputs : List Nat := xs.map (· &&& dom)

def states0 : List (List Nat) := []

def states1 : List (List Nat) := []

def states2_0 : List (List Nat) := [
  [E 0xcccc, E 0xfaf0, E 0xff00],
  [E 0xeecc, E 0xf0f0, E 0xff00]]

def states2 : List (List Nat) := states2_0

def states3_0 : List (List Nat) := [
  [E 0xaa00, E 0xcccc, E 0xf0f0, E 0xff00],
  [E 0xaaaa, E 0xcccc, E 0xf0f0, E 0xff00],
  [E 0xcccc, E 0xeeee, E 0xf0f0, E 0xff00],
  [E 0xcccc, E 0xf0f0, E 0xfafa, E 0xff00]]

def states3 : List (List Nat) := states3_0

def states4_0 : List (List Nat) := [
  [E 0xaaaa, E 0xcccc, E 0xf0f0, E 0xff00]]

def states4 : List (List Nat) := states4_0

def states : Nat → List (List Nat)
  | 0 => states0
  | 1 => states1
  | 2 => states2
  | 3 => states3
  | 4 => states4
  | _ => []

def containsPerm (level : List (List Nat)) (ws : List Nat) : Bool :=
  level.any (fun ys => ws.isPerm ys)

def closes : Nat → List Nat → Bool
  | 0, ws => !(ws == [target])
  | s + 1, ws =>
    !(nextD dom (s + 2 - ws.length) ws
      (fun ys => coversP pairs s ys && !(containsPerm (states s) ys)))

theorem validPairs :
    pairs.all (fun p => dom.testBit p.1 && dom.testBit p.2 &&
      !target.testBit p.1 && target.testBit p.2) = true := by
  decide +kernel

theorem states0_checked : ∀ ws ∈ states 0, closes 0 ws = true := by
  simp [states, states0]

theorem states1_checked : ∀ ws ∈ states 1, closes 1 ws = true := by
  simp [states, states1]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states2_0_checked : ∀ ws ∈ states2_0, closes 2 ws = true := by
  decide +kernel

theorem states2_checked : ∀ ws ∈ states 2, closes 2 ws = true :=
  states2_0_checked

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states3_0_checked : ∀ ws ∈ states3_0, closes 3 ws = true := by
  decide +kernel

theorem states3_checked : ∀ ws ∈ states 3, closes 3 ws = true :=
  states3_0_checked

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states4_0_checked : ∀ ws ∈ states4_0, closes 4 ws = true := by
  decide +kernel

theorem states4_checked : ∀ ws ∈ states 4, closes 4 ws = true :=
  states4_0_checked

theorem allChecked : ∀ k ≤ 4, ∀ ws ∈ states k, closes k ws = true := by
  intro k hk
  interval_cases k
  · exact states0_checked
  · exact states1_checked
  · exact states2_checked
  · exact states3_checked
  · exact states4_checked

theorem noRunListed :
    ∀ s ≤ 4, ∀ ws ∈ states s, ¬ RunD dom target s ws := by
  intro s
  induction s with
  | zero =>
    intro _ ws hw hr
    have h := allChecked 0 (by decide) ws hw
    simp [closes, zero_done hr rfl] at h
  | succ s ih =>
    intro hs ws hw hr
    have hn : ∀ ys, RunD dom target s ys →
        (coversP pairs s ys && !(containsPerm (states s) ys)) = true := by
      intro ys hy
      have hc := coversP_ok (d := dom) (T := threshold) (by decide) pairs validPairs hy
      have hno : containsPerm (states s) ys = false := by
        cases h : containsPerm (states s) ys with
        | false => rfl
        | true =>
          obtain ⟨zs, hz, hp⟩ := List.any_eq_true.1 h
          exact False.elim (ih (by omega) zs hz (Run.perm (List.isPerm_iff.1 hp) hy))
      simp [hc, hno]
    have hnext := nextD_complete hr s rfl ws (List.Perm.refl _) _ hn
    have h := allChecked (s + 1) hs ws hw
    simp only [closes, hnext, Bool.not_true, Bool.false_eq_true] at h

theorem initialListed (s : Nat) (lo : 3 ≤ s) (hi : s ≤ 4) : inputs ∈ states s := by
  interval_cases s <;> decide +kernel

theorem properInputs : ∀ ws ∈ inputs.sublists, ws ≠ inputs →
    unorientedCov pairs ws = false := by
  decide +kernel

theorem noThresholdCircuit : Lower dom xs threshold 5 := by
  intro p bank hReach hOut
  by_contra! hsmall
  have hnc : ¬ IsConst dom threshold := by
    have h : isConstB dom threshold = false := by decide
    intro hc
    rw [(isConstB_iff _ _).2 hc] at h
    contradiction
  obtain ⟨s, ws, hsp, hn, hw, hr⟩ :=
    reach_to_run (d := dom) (by decide) hnc hReach hOut
  change RunD dom target s ws at hr
  obtain ⟨ys, hsub, hperm⟩ : ∃ ys, ys.Sublist inputs ∧ ws.Perm ys := by
    refine ⟨inputs.filter (fun w => decide (w ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hn
      (List.Nodup.filter _ (by decide : inputs.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hw x hx, hx⟩, fun hx => hx.2⟩
  have hrun := Run.perm hperm hr
  by_cases heq : ys = inputs
  · subst ys
    have hlen := run_len hrun
    change 4 ≤ s + 1 at hlen
    exact noRunListed s (by omega) inputs (initialListed s (by omega) (by omega)) hrun
  · have hcov := unorientedCov_ok (d := dom) (T := threshold) (by decide) pairs validPairs hrun
    have hbad := properInputs ys (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad
    contradiction

def thresholdFn (x : Fin 4 → Bool) : Bool := (65216 : Nat).testBit (tableIndex x)

set_option maxRecDepth 40000 in
theorem thresholdTable : ∀ r : Fin 256, threshold.testBit r.val = thresholdFn (pt r.val) := by
  decide +kernel

theorem thresholdLower : ∀ t, HasCircuitSize 4 thresholdFn t → 5 ≤ t :=
  lower_to_circuit thresholdFn threshold 5 thresholdTable noThresholdCircuit

end Leaf4_fec0_5

namespace Leaf4_fee0_5

open Bridge4

def pairs : List (Nat × Nat) := [(3, 5), (3, 9), (4, 5), (8, 12), (4, 12), (8, 9), (4, 6), (1, 5), (8, 10)]

def dom : Nat := mask256

def threshold : Nat := E 0xfee0

def target : Nat := threshold &&& dom

def inputs : List Nat := xs.map (· &&& dom)

def states0 : List (List Nat) := []

def states1 : List (List Nat) := []

def states2_0 : List (List Nat) := [
  [E 0xeeee, E 0xf0f0, E 0xff00]]

def states2 : List (List Nat) := states2_0

def states3_0 : List (List Nat) := [
  [E 0xaaaa, E 0xcccc, E 0xf0f0, E 0xff00],
  [E 0xaaaa, E 0xeeee, E 0xf0f0, E 0xff00],
  [E 0xcccc, E 0xeeee, E 0xf0f0, E 0xff00],
  [E 0xeeee, E 0xf0f0, E 0xff00]]

def states3 : List (List Nat) := states3_0

def states4_0 : List (List Nat) := [
  [E 0xaaaa, E 0xcccc, E 0xf0f0, E 0xff00]]

def states4 : List (List Nat) := states4_0

def states : Nat → List (List Nat)
  | 0 => states0
  | 1 => states1
  | 2 => states2
  | 3 => states3
  | 4 => states4
  | _ => []

def containsPerm (level : List (List Nat)) (ws : List Nat) : Bool :=
  level.any (fun ys => ws.isPerm ys)

def closes : Nat → List Nat → Bool
  | 0, ws => !(ws == [target])
  | s + 1, ws =>
    !(nextD dom (s + 2 - ws.length) ws
      (fun ys => coversP pairs s ys && !(containsPerm (states s) ys)))

theorem validPairs :
    pairs.all (fun p => dom.testBit p.1 && dom.testBit p.2 &&
      !target.testBit p.1 && target.testBit p.2) = true := by
  decide +kernel

theorem states0_checked : ∀ ws ∈ states 0, closes 0 ws = true := by
  simp [states, states0]

theorem states1_checked : ∀ ws ∈ states 1, closes 1 ws = true := by
  simp [states, states1]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states2_0_checked : ∀ ws ∈ states2_0, closes 2 ws = true := by
  decide +kernel

theorem states2_checked : ∀ ws ∈ states 2, closes 2 ws = true :=
  states2_0_checked

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states3_0_checked : ∀ ws ∈ states3_0, closes 3 ws = true := by
  decide +kernel

theorem states3_checked : ∀ ws ∈ states 3, closes 3 ws = true :=
  states3_0_checked

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states4_0_checked : ∀ ws ∈ states4_0, closes 4 ws = true := by
  decide +kernel

theorem states4_checked : ∀ ws ∈ states 4, closes 4 ws = true :=
  states4_0_checked

theorem allChecked : ∀ k ≤ 4, ∀ ws ∈ states k, closes k ws = true := by
  intro k hk
  interval_cases k
  · exact states0_checked
  · exact states1_checked
  · exact states2_checked
  · exact states3_checked
  · exact states4_checked

theorem noRunListed :
    ∀ s ≤ 4, ∀ ws ∈ states s, ¬ RunD dom target s ws := by
  intro s
  induction s with
  | zero =>
    intro _ ws hw hr
    have h := allChecked 0 (by decide) ws hw
    simp [closes, zero_done hr rfl] at h
  | succ s ih =>
    intro hs ws hw hr
    have hn : ∀ ys, RunD dom target s ys →
        (coversP pairs s ys && !(containsPerm (states s) ys)) = true := by
      intro ys hy
      have hc := coversP_ok (d := dom) (T := threshold) (by decide) pairs validPairs hy
      have hno : containsPerm (states s) ys = false := by
        cases h : containsPerm (states s) ys with
        | false => rfl
        | true =>
          obtain ⟨zs, hz, hp⟩ := List.any_eq_true.1 h
          exact False.elim (ih (by omega) zs hz (Run.perm (List.isPerm_iff.1 hp) hy))
      simp [hc, hno]
    have hnext := nextD_complete hr s rfl ws (List.Perm.refl _) _ hn
    have h := allChecked (s + 1) hs ws hw
    simp only [closes, hnext, Bool.not_true, Bool.false_eq_true] at h

theorem initialListed (s : Nat) (lo : 3 ≤ s) (hi : s ≤ 4) : inputs ∈ states s := by
  interval_cases s <;> decide +kernel

theorem properInputs : ∀ ws ∈ inputs.sublists, ws ≠ inputs →
    unorientedCov pairs ws = false := by
  decide +kernel

theorem noThresholdCircuit : Lower dom xs threshold 5 := by
  intro p bank hReach hOut
  by_contra! hsmall
  have hnc : ¬ IsConst dom threshold := by
    have h : isConstB dom threshold = false := by decide
    intro hc
    rw [(isConstB_iff _ _).2 hc] at h
    contradiction
  obtain ⟨s, ws, hsp, hn, hw, hr⟩ :=
    reach_to_run (d := dom) (by decide) hnc hReach hOut
  change RunD dom target s ws at hr
  obtain ⟨ys, hsub, hperm⟩ : ∃ ys, ys.Sublist inputs ∧ ws.Perm ys := by
    refine ⟨inputs.filter (fun w => decide (w ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hn
      (List.Nodup.filter _ (by decide : inputs.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hw x hx, hx⟩, fun hx => hx.2⟩
  have hrun := Run.perm hperm hr
  by_cases heq : ys = inputs
  · subst ys
    have hlen := run_len hrun
    change 4 ≤ s + 1 at hlen
    exact noRunListed s (by omega) inputs (initialListed s (by omega) (by omega)) hrun
  · have hcov := unorientedCov_ok (d := dom) (T := threshold) (by decide) pairs validPairs hrun
    have hbad := properInputs ys (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad
    contradiction

def thresholdFn (x : Fin 4 → Bool) : Bool := (65248 : Nat).testBit (tableIndex x)

set_option maxRecDepth 40000 in
theorem thresholdTable : ∀ r : Fin 256, threshold.testBit r.val = thresholdFn (pt r.val) := by
  decide +kernel

theorem thresholdLower : ∀ t, HasCircuitSize 4 thresholdFn t → 5 ≤ t :=
  lower_to_circuit thresholdFn threshold 5 thresholdTable noThresholdCircuit

end Leaf4_fee0_5

namespace Leaf5_fffef8a8_7

open Bridge5

def pairs : List (Nat × Nat) := [(10, 18), (1, 3), (16, 17), (9, 13), (6, 14), (4, 20), (10, 11), (16, 20), (9, 25), (6, 5), (16, 18), (16, 24), (10, 12), (6, 18), (9, 3), (9, 5), (2, 18), (4, 5), (4, 12), (6, 3), (6, 20), (9, 11), (9, 24), (10, 3), (10, 14)]

def dom : Nat := mask256

def threshold : Nat := E 0xfffef8a8

def target : Nat := threshold &&& dom

def inputs : List Nat := xs.map (· &&& dom)

def states0 : List (List Nat) := []

def states1 : List (List Nat) := []

def states2_0 : List (List Nat) := [
  [E 0xfcfcf8f8, E 0xffaaffaa, E 0xffff0000],
  [E 0xfcfcfcfc, E 0xffaafaaa, E 0xffff0000]]

def states2 : List (List Nat) := states2_0

def states3_0 : List (List Nat) := [
  [E 0xaaaaaaaa, E 0xfcfcf8f8, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xfcfcfcfc, E 0xff00f000, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xfcfcfcfc, E 0xff00ff00, E 0xfffff000],
  [E 0xcccc8888, E 0xf0f0f0f0, E 0xffaaffaa, E 0xffff0000],
  [E 0xcccccccc, E 0xf0f0f0f0, E 0xffaafaaa, E 0xffff0000],
  [E 0xcccccccc, E 0xf0f0f0f0, E 0xffaaffaa, E 0xffff8888],
  [E 0xcccccccc, E 0xf8f8f8f8, E 0xffaaffaa, E 0xffff0000],
  [E 0xfaaafaaa, E 0xfcfcfcfc, E 0xff00ff00, E 0xffff0000],
  [E 0xfafafafa, E 0xfcfcfcfc, E 0xffaaffaa, E 0xffff0000]]

def states3 : List (List Nat) := states3_0

def states4_0 : List (List Nat) := [
  [E 0xc0c0c0c, E 0xaaaaaaaa, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0x55005500, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xffff0000],
  [E 0x88888888, E 0xcccccccc, E 0xf0f0f0f0, E 0xffaaffaa, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccc8888, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00f000, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff8888],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffffa0a0],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xfffff000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff88ff88, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xffa0ffa0, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xffaaff00, E 0xffff0000]]

def states4_1 : List (List Nat) := [
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xffaaffaa, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xffccff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xfff0ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf8f8f8f8, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xfafaf0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xfcfcf0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xff00ff00, E 0xfff0f0f0, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xecececec, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xeeeecccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xf000f000, E 0xfcfcfcfc, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xf0f0f0f0, E 0xfcccfccc, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xf0f0f0f0, E 0xfcfccccc, E 0xff00ff00, E 0xffff0000]]

def states4_2 : List (List Nat) := [
  [E 0xaaaaaaaa, E 0xf0f0f0f0, E 0xfcfcfcfc, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xf0f0f0f0, E 0xfcfcfcfc, E 0xffaaffaa, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xf0f0f0f0, E 0xff00ff00, E 0xffcccccc, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xfafafafa, E 0xfcfcfcfc, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xfcfcfcfc, E 0xff00ff00, E 0xffff0000, E 0xfffff0f0],
  [E 0xcccccccc, E 0xeeeeaaaa, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xcccccccc, E 0xf0f0f0f0, E 0xfaaafaaa, E 0xff00ff00, E 0xffff0000],
  [E 0xcccccccc, E 0xf0f0f0f0, E 0xfafaaaaa, E 0xff00ff00, E 0xffff0000],
  [E 0xcccccccc, E 0xf0f0f0f0, E 0xfafafafa, E 0xffaaffaa, E 0xffff0000],
  [E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffaaaaaa, E 0xffff0000],
  [E 0xcccccccc, E 0xf0f0f0f0, E 0xffaaffaa, E 0xffff0000, E 0xffffaaaa]]

def states4 : List (List Nat) := states4_0 ++ (states4_1 ++ (states4_2))

def states5_0 : List (List Nat) := [
  [E 0xffff, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00],
  [E 0xffff, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xff00ff, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xff00ff, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xffff0000],
  [E 0xf0f0f0f, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xf0f0f0f, E 0xaaaaaaaa, E 0xcccccccc, E 0xff00ff00, E 0xffff0000],
  [E 0x33333333, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0x33333333, E 0xaaaaaaaa, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0x55555555, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0x55555555, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0x88888888, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xa0a0a0a0, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000]]

def states5_1 : List (List Nat) := [
  [E 0xaa00aa00, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaa0000, E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xc0c0c0c0, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcc00cc00, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccc0000, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xeeeeeeee, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf000f000, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f00000, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xfafafafa, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xfcfcfcfc, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff000000, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffaaffaa, E 0xffff0000]]

def states5_2 : List (List Nat) := [
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffccffcc, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xfff0fff0, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000, E 0xffffaaaa],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000, E 0xffffcccc],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000, E 0xfffff0f0],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000, E 0xffffff00],
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xffaaffaa, E 0xffff0000],
  [E 0xaaaaaaaa, E 0xf0f0f0f0, E 0xfcfcfcfc, E 0xff00ff00, E 0xffff0000]]

def states5 : List (List Nat) := states5_0 ++ (states5_1 ++ (states5_2))

def states6_0 : List (List Nat) := [
  [E 0xaaaaaaaa, E 0xcccccccc, E 0xf0f0f0f0, E 0xff00ff00, E 0xffff0000]]

def states6 : List (List Nat) := states6_0

def states : Nat → List (List Nat)
  | 0 => states0
  | 1 => states1
  | 2 => states2
  | 3 => states3
  | 4 => states4
  | 5 => states5
  | 6 => states6
  | _ => []

def containsPerm (level : List (List Nat)) (ws : List Nat) : Bool :=
  level.any (fun ys => ws.isPerm ys)

def closes : Nat → List Nat → Bool
  | 0, ws => !(ws == [target])
  | s + 1, ws =>
    !(nextD dom (s + 2 - ws.length) ws
      (fun ys => coversP pairs s ys && !(containsPerm (states s) ys)))

theorem validPairs :
    pairs.all (fun p => dom.testBit p.1 && dom.testBit p.2 &&
      !target.testBit p.1 && target.testBit p.2) = true := by
  decide +kernel

theorem states0_checked : ∀ ws ∈ states 0, closes 0 ws = true := by
  simp [states, states0]

theorem states1_checked : ∀ ws ∈ states 1, closes 1 ws = true := by
  simp [states, states1]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states2_0_checked : ∀ ws ∈ states2_0, closes 2 ws = true := by
  decide +kernel

theorem states2_checked : ∀ ws ∈ states 2, closes 2 ws = true :=
  states2_0_checked

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states3_0_checked : ∀ ws ∈ states3_0, closes 3 ws = true := by
  decide +kernel

theorem states3_checked : ∀ ws ∈ states 3, closes 3 ws = true :=
  states3_0_checked

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states4_0_checked : ∀ ws ∈ states4_0, closes 4 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states4_1_checked : ∀ ws ∈ states4_1, closes 4 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states4_2_checked : ∀ ws ∈ states4_2, closes 4 ws = true := by
  decide +kernel

theorem states4_checked : ∀ ws ∈ states 4, closes 4 ws = true := by
  intro ws hw
  change ws ∈ states4 at hw
  rcases List.mem_append.1 hw with h | hw
  · exact states4_0_checked ws h
  rcases List.mem_append.1 hw with h | hw
  · exact states4_1_checked ws h
  exact states4_2_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states5_0_checked : ∀ ws ∈ states5_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states5_1_checked : ∀ ws ∈ states5_1, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states5_2_checked : ∀ ws ∈ states5_2, closes 5 ws = true := by
  decide +kernel

theorem states5_checked : ∀ ws ∈ states 5, closes 5 ws = true := by
  intro ws hw
  change ws ∈ states5 at hw
  rcases List.mem_append.1 hw with h | hw
  · exact states5_0_checked ws h
  rcases List.mem_append.1 hw with h | hw
  · exact states5_1_checked ws h
  exact states5_2_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem states6_0_checked : ∀ ws ∈ states6_0, closes 6 ws = true := by
  decide +kernel

theorem states6_checked : ∀ ws ∈ states 6, closes 6 ws = true :=
  states6_0_checked

theorem allChecked : ∀ k ≤ 6, ∀ ws ∈ states k, closes k ws = true := by
  intro k hk
  interval_cases k
  · exact states0_checked
  · exact states1_checked
  · exact states2_checked
  · exact states3_checked
  · exact states4_checked
  · exact states5_checked
  · exact states6_checked

theorem noRunListed :
    ∀ s ≤ 6, ∀ ws ∈ states s, ¬ RunD dom target s ws := by
  intro s
  induction s with
  | zero =>
    intro _ ws hw hr
    have h := allChecked 0 (by decide) ws hw
    simp [closes, zero_done hr rfl] at h
  | succ s ih =>
    intro hs ws hw hr
    have hn : ∀ ys, RunD dom target s ys →
        (coversP pairs s ys && !(containsPerm (states s) ys)) = true := by
      intro ys hy
      have hc := coversP_ok (d := dom) (T := threshold) (by decide) pairs validPairs hy
      have hno : containsPerm (states s) ys = false := by
        cases h : containsPerm (states s) ys with
        | false => rfl
        | true =>
          obtain ⟨zs, hz, hp⟩ := List.any_eq_true.1 h
          exact False.elim (ih (by omega) zs hz (Run.perm (List.isPerm_iff.1 hp) hy))
      simp [hc, hno]
    have hnext := nextD_complete hr s rfl ws (List.Perm.refl _) _ hn
    have h := allChecked (s + 1) hs ws hw
    simp only [closes, hnext, Bool.not_true, Bool.false_eq_true] at h

theorem initialListed (s : Nat) (lo : 4 ≤ s) (hi : s ≤ 6) : inputs ∈ states s := by
  interval_cases s <;> decide +kernel

theorem properInputs : ∀ ws ∈ inputs.sublists, ws ≠ inputs →
    unorientedCov pairs ws = false := by
  decide +kernel

theorem noThresholdCircuit : Lower dom xs threshold 7 := by
  intro p bank hReach hOut
  by_contra! hsmall
  have hnc : ¬ IsConst dom threshold := by
    have h : isConstB dom threshold = false := by decide
    intro hc
    rw [(isConstB_iff _ _).2 hc] at h
    contradiction
  obtain ⟨s, ws, hsp, hn, hw, hr⟩ :=
    reach_to_run (d := dom) (by decide) hnc hReach hOut
  change RunD dom target s ws at hr
  obtain ⟨ys, hsub, hperm⟩ : ∃ ys, ys.Sublist inputs ∧ ws.Perm ys := by
    refine ⟨inputs.filter (fun w => decide (w ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hn
      (List.Nodup.filter _ (by decide : inputs.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hw x hx, hx⟩, fun hx => hx.2⟩
  have hrun := Run.perm hperm hr
  by_cases heq : ys = inputs
  · subst ys
    have hlen := run_len hrun
    change 5 ≤ s + 1 at hlen
    exact noRunListed s (by omega) inputs (initialListed s (by omega) (by omega)) hrun
  · have hcov := unorientedCov_ok (d := dom) (T := threshold) (by decide) pairs validPairs hrun
    have hbad := properInputs ys (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad
    contradiction

def thresholdFn (x : Fin 5 → Bool) : Bool := (4294899880 : Nat).testBit (tableIndex x)

set_option maxRecDepth 40000 in
theorem thresholdTable : ∀ r : Fin 256, threshold.testBit r.val = thresholdFn (pt r.val) := by
  decide +kernel

theorem thresholdLower : ∀ t, HasCircuitSize 5 thresholdFn t → 7 ≤ t :=
  lower_to_circuit thresholdFn threshold 7 thresholdTable noThresholdCircuit

end Leaf5_fffef8a8_7

namespace Leaf6_fffffaf8ffc08880_9

open Bridge6

def pairs : List (Nat × Nat) := [(21, 36), (13, 24), (18, 22), (21, 29), (6, 7), (34, 50), (9, 11), (14, 46), (40, 41), (19, 24), (19, 51), (42, 36), (21, 23), (33, 41), (33, 37), (13, 29), (9, 41), (42, 48), (18, 26), (42, 11), (18, 48), (13, 7), (14, 22), (19, 7), (33, 49), (40, 44), (33, 35), (14, 11), (20, 52), (13, 37), (3, 11), (8, 24), (20, 22), (20, 24), (34, 35), (42, 26), (13, 41), (21, 7), (3, 35), (42, 46), (42, 58), (3, 7), (6, 22), (10, 11), (13, 11), (14, 7), (19, 11), (20, 28), (21, 22), (33, 48), (5, 37), (6, 36), (10, 24), (13, 15), (14, 15), (16, 48), (19, 22), (19, 23), (42, 41)]

def dom : Nat := mask256

def threshold : Nat := E 0xfffffaf8ffc08880

def target : Nat := threshold &&& dom

def inputs : List Nat := xs.map (· &&& dom)

def level4_0_0 : List (List Nat) := [
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff8888ffff8888, E 0xffffffff00000000]]

def level4_1_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xffc0ffc0ffc0ffc0, E 0xfffff0f0ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xff00ff00ff00ff00, E 0xfff0faf0fff0faf0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xffc0ffc0ffc0ffc0, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000]]

def level4_2_0 : List (List Nat) := [
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffffafa00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xfaf0faf0faf0faf0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000]]

def level4_3_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfaf0faf0faf0faf0, E 0xffff0000ffff0000, E 0xffffffffff000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfffff0f0ffff0000, E 0xffffffffc0c0c0c0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0c0c0c0c0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xfaf0faf0faf0faf0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level4_4_0 : List (List Nat) := [
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00fa00ff00fa00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xff00aa00ff00aa00, E 0xfff0faf0fff0faf0, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level4_5_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xffc0ffc0ffc0ffc0, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffcccccccccc, E 0xffffaa88ffff8888, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffccccffcccccc, E 0xffffffff00000000]]

def level4_6_0 : List (List Nat) := [
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaa88ffff8888, E 0xffffffff00000000],
  [E 0xf0f0f0f0c0c0c0c0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccaa88cccc8888, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_0_0 : List (List Nat) := [
  [E 0x7777000077770000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffffff00000000],
  [E 0xaaaaaaaaaa88aa88, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0c0c0c0c0, E 0xfff0fff0ffc0ffc0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffccffccffc0ffc0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfff0fff0ff00ff00, E 0xfffff0f0ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfff0fff0fff0fff0, E 0xfffff0f0ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff0f0fff0f0f0, E 0xffffffff00000000]]

def level5_1_0 : List (List Nat) := [
  [E 0xaa00aa00ff00ff00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0c0c0c0c0c0c0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc8c88888c8c88888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xeecceecccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfffcfffccccccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffcccccccccc, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xeaeaaaaaeaeaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccaa88ffccaa88, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfffaaaaafffaaaaa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffaaaaaa, E 0xffffffff00000000]]

def level5_2_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff55ff55ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xddddddddcccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfccccccccc, E 0xfff0fff0ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xeaeaeaeaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffffafaffffaaaa, E 0xffffffff00000000]]

def level5_3_0 : List (List Nat) := [
  [E 0xa0a0aaaaa0a0aaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaa0000aaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xfffff0f0ffff0000, E 0xffffffff00000000]]

def level5_4_0 : List (List Nat) := [
  [E 0xaaaaaa00aaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xa0a0a0aaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xffc0ffc0ffc0ffc0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfffff000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffaaff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafaaaaaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaaaaaffaaaaaa, E 0xffff0000ffff0000, E 0xffffffffff000000],
  [E 0xccccddddccccdddd, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_5_0 : List (List Nat) := [
  [E 0x8888888888888888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfffcfffcff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xfffffff0ff00ff00, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xffccccccffcccccc, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xfafafafaaaaaaaaa, E 0xfcfcfcfccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_6_0 : List (List Nat) := [
  [E 0x8888888888888888, E 0xcccccccccccccccc, E 0xfaf0faf0faf0faf0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffffc0c0c0c0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfafaf0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfff0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaacccc8888, E 0xffffffff00000000]]

def level5_7_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0f0f0c0c0f0f0, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffffcc000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfff0fff0ffc0ffc0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccccccffcccccc, E 0xffff0000ffff0000, E 0xffffffffff000000],
  [E 0xcccccccccccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffffff000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000]]

def level5_8_0 : List (List Nat) := [
  [E 0xffffff00000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000],
  [E 0xaa00aa00aa00aa00, E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaa8aaa8aaa8aaa8, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaa88888888, E 0xcccccccccccccccc, E 0xf0f0f0f0c0c0c0c0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f3f3f3f3, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfff0f0f0fff0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xfcccccccfccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffcccccccccccc, E 0xfffff0f0f0f0f0f0, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafaaaaafafaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffaaaaaaaaaaaa, E 0xffffff00ff00ff00, E 0xffffffff00000000]]

def level5_9_0 : List (List Nat) := [
  [E 0xcccccccccccc, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa88aa88aa88aa88, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaa8888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0c0c0c0c0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_10_0 : List (List Nat) := [
  [E 0xaaaa0000aaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8888888888888888, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0c0c0c0c0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xccccc8c8ccccc8c8, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff80ff80ff80ff80, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffccffccff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffff00ff00ff00, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcdcdcdcdcdcdcdcd, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xbbbbaaaabbbbaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffffafafffffafa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafafafafafa, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000]]

def level5_11_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xc8c8c8c8c8c8c8c8, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xccccccccc8c8c8c8, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffc0c0ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffa0ffa0ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfaf0faf0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccc88cccccc88, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xfffff0f0f0f0f0f0, E 0xffffffff00000000]]

def level5_12_0 : List (List Nat) := [
  [E 0xff00ff00ff00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcc00cccccccccc, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x33003300ff00ff00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8800ffff8800, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffc0ffc0ffc0ffc0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ee00ff00ee00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xfffff0f0ffff0000, E 0xffffffff00000000]]

def level5_13_0 : List (List Nat) := [
  [E 0x8888888888888888, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xffc0ffc0ffc0ffc0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xccccccccccc0ccc0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f000f000f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0c0c0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffffffff0000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffffffff000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_14_0 : List (List Nat) := [
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfaaafaaaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaaaaaaaaa, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_15_0 : List (List Nat) := [
  [E 0xaaaaaaaa88888888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00cc00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_16_0 : List (List Nat) := [
  [E 0x3333000033330000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0x88888888cccccccc, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaa00000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffa0a0ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfff0fff000000000, E 0xffff0000ffff0000, E 0xffffffffff00ff00],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf8f8f8f8f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfaf0faf0faf0faf0, E 0xff000000ff000000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfaf0faf0faf0faf0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xececececcccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0c0c0c0c0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffccccffffcccc, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xfcccfccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_16_1 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffcccccccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaabbbbbbbb, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffc0c0ffffc0c0, E 0xffffffff00000000]]

def bucket5_16 : List (List Nat) := level5_16_0 ++ (level5_16_1)

def level5_17_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff55ff00ff55, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfff0fff0ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xffc0ffc0ffc0ffc0, E 0xffff0000ffff0000, E 0xfffff0f0fffff0f0, E 0xffffffff00000000]]

def level5_18_0 : List (List Nat) := [
  [E 0xc0c0c0ccccccccc, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00aa00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaafafaaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffaaaaaaffaaaaaa, E 0xfff0f0f0fff0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_19_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0fff0fff0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xddccddccddccddcc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xeeeecccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffcccccccccccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xffc0ffc0ffc0ffc0, E 0xffff0000ffff0000, E 0xffffccccffffcccc, E 0xffffffff00000000],
  [E 0xaaffaaaaaaffaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xeeeeaaaaeeeeaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_20_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffcccccccccccc, E 0xffffff00ff00ff00, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffccffcc, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000]]

def level5_21_0 : List (List Nat) := [
  [E 0xcccccc00cccccc, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaa8a8a8a8, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xffccccccffcccccc, E 0xfff0f0f0fff0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafaaaaaaaaa, E 0xfff0fff0ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ff000000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffff00ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xfafafafaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfff0f0f0fff0f0f0, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_22_0 : List (List Nat) := [
  [E 0xaa00aaaaaa00aaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffc0ffc0ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0c0c0c0c0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_23_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xa0aaaaa0a0aaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xccccc8c8ccccc8c8, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xeeeeaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffcc00ffffcc00, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffccffccff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffff00ff00ff00, E 0xffffffff00000000]]

def level5_24_0 : List (List Nat) := [
  [E 0xaa88aa8888888888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa88aa8888888888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffcccccccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0a0a0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00fa00ff00fa00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffffafa00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00aa00ff00aa00, E 0xfff0faf0fff0faf0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcfcfcccccfcfcccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xc8c8c8c8c8c8c8c8, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xeeaaaaaaeeaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafafafaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaaaaaaaaa, E 0xffffcccccccccccc, E 0xffffffff00000000]]

def level5_25_0 : List (List Nat) := [
  [E 0xaaaaaa88aaaaaa88, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0c0c0c0c0c0c0, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfffff0f0ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0ccccc0c0cccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfff0faf0fff0faf0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffaaaaaaffaaaaaa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff5555ffff5555, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffc0ffc0ffc0ffc0, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_26_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfffff0f0ffff0000, E 0xffffffff00000000, E 0xfffffffff0f0f0f0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffcccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffcccccccccccc, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaaaaaffaaaaaa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaeeeeaaaa, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000, E 0xffffffffcccccccc]]

def level5_27_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xeecccccceecccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfccccccccc, E 0xff00ff00ff00ff00, E 0xfffff0f0ffff0000, E 0xffffffff00000000]]

def level5_28_0 : List (List Nat) := [
  [E 0xaa88aa88aa88aa88, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccccccc],
  [E 0xaaaaaaaa88888888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffccffcc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000fff00000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfffff0f0ffff0000, E 0xfffffafaffffaaaa, E 0xffffffff00000000]]

def level5_29_0 : List (List Nat) := [
  [E 0xaa00aa00aa00aa00, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaa0aaa0, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaa00ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfff0f0f0fff0f0f0, E 0xffff0000ffff0000, E 0xffffffffff000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccccccffcccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xffccffccff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccccccc],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xfaf0faf0faf0faf0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffcccccccccc, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_30_0 : List (List Nat) := [
  [E 0xf0f0f000f0f0f0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffffaa000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfcf0f0f0fcf0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xc0c0c0c0c0c0c0c0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaa00000000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffff8888, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffffafaaaaaaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff55ff00ff55, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfff0fff0ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_31_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffcc0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf8f0f8f0f8f0f8f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaffffaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xbabababababababa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00aa00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffccccffff0000, E 0xffffffff00000000]]

def level5_32_0 : List (List Nat) := [
  [E 0x8888aaaa8888aaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffffc0c00000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00fff0ff00fff0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafafafafafa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_33_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xfcfccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfaaaaaaafaaaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_34_0 : List (List Nat) := [
  [E 0xf0f0000ffff0000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffffff00000000],
  [E 0xaa00aa00aa00aa00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffffff000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffc0ff00ffc0ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfff0ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xccccddddccccdddd, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffccffcc, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xaabbaabbaabbaabb, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_35_0 : List (List Nat) := [
  [E 0xaa88aa88aa88aa88, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffff00ff00],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff88ff88ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xffff0000ffff0000, E 0xfffff0f0f0f0f0f0, E 0xffffff00ff00ff00, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xeeeeaaaaeeeeaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_36_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff000f00ff000f00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8080ffff8080, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfcfcf0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffccccffcccccc, E 0xffffffff00000000],
  [E 0xc8c88888c8c88888, E 0xf0f0f0f0f0f0f0f0, E 0xfafaaaaafafaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level5_37_0 : List (List Nat) := [
  [E 0x2222aaaa2222aaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffffff000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffccff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0c0c0c0c0, E 0xfcfcfcfccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffffcfccccccccc, E 0xffffffff00000000],
  [E 0xafafaaaaafafaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0a0a0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00fa00ff00fa00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffeeaaaaffeeaaaa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xfffffafa00000000],
  [E 0xcccccccccccccccc, E 0xff00aa00ff00aa00, E 0xfff0faf0fff0faf0, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_38_0 : List (List Nat) := [
  [E 0xaaaaaaaa00000000, E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0c0f0c0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffccff00ff00, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaa88ffffaa88, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfff0faf0fff0faf0, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level5_39_0 : List (List Nat) := [
  [E 0x50f050f050f050f0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x88cc88cc88cc88cc, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0e0e0e0e0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaaaaaaaaaaaaa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaaaaaaaaa, E 0xfffff0f0f0f0f0f0, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaaaaaffaaaaaa, E 0xffccccccffcccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffcccccccccccc, E 0xffffffff00000000]]

def level5_40_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xccc8ccc8ccc8ccc8, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff80808080],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf3f3f0f0f3f3f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000, E 0xffffffffcccccccc]]

def level5_41_0 : List (List Nat) := [
  [E 0xf000f00ff00ff00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x3f003f003f003f00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccc88cccccc88, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff88008800],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff0f0f0f0f0f0, E 0xffffffff00000000]]

def level5_42_0 : List (List Nat) := [
  [E 0xf0f0f0f0f0f0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8a8a8a8a8a8a8a8a, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ee00ff00ee00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfffff0f0ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfaf0f0f0faf0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfaf0faf0faf0faf0, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffff00ff00],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xffccffcccccccccc, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffff00ff00],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfefeaaaafefeaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccccccffcccccc, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_0_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xff33ff33ff33ff33, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffccccffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfcfcfcfcfc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccccccc],
  [E 0xcccccccc00000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_1_0 : List (List Nat) := [
  [E 0xff00ff00ff00ff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xf0f00000f0f0000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa00aa00aa00aa00, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0a0a0a0a0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafaf0f0fafaf0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcccfcccfcccfccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfff0f0f0fff0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffa0a0ffffa0a0, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffccffffffcc, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffff0f0f0f0f],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffffffcccc]]

def level6_1_1 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffccffccffccffcc, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffccffcc, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccccccc],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff000000ff000000, E 0xff00ff00ff00ff00, E 0xffaaaaaaffaaaaaa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000, E 0xffffffffcccccccc]]

def bucket6_1 : List (List Nat) := level6_1_0 ++ (level6_1_1)

def level6_2_0 : List (List Nat) := [
  [E 0x3333ffff3333ffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8888888888888888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafafafafafa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xf0f0f0f0f0f0f0f0, E 0xfff0fff0ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xff00ff00ff00ff00, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0c0c0c0c0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaffaaffaaffaa, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_3_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c00000c0c00000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccc000000000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xf0f0fffff0f0ffff, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00aa00aa00, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xeeeeeeeeeeeeeeee, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xfffffafafffffafa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffff00ffffff00, E 0xffffffff00000000]]

def level6_4_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xafafafafafafafaf, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccc00cc00, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xccccffffccccffff, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeeaaeeaaeeaaeeaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafa00000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff000000ff000000, E 0xff00ff00ff00ff00, E 0xffccccccffcccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff000000000000, E 0xffff0000ffff0000, E 0xffffcccccccccccc, E 0xffffffff00000000],
  [E 0xcc00cc00cc00cc00, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f00000f0f00000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff000000ff000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_5_0 : List (List Nat) := [
  [E 0xffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x33003300330033, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaa0a0a0a0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfefefefefefefefe, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00f000f000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfffcfffcfffcfffc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xc0c0c0c0c0c0c0c0, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffaaffffffaa, E 0xffffffff00000000]]

def level6_6_0 : List (List Nat) := [
  [E 0xff00ff00ff00ff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffffff00ffffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x3333333333333333, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccc00000000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccccccc],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcf0f0fcfcf0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffffff00ff00, E 0xffffffffffff0000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000, E 0xfffffffff0f0f0f0]]

def level6_7_0 : List (List Nat) := [
  [E 0xff000000ff0000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0f00000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x33ff33ff33ff33ff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc8c8c8c8c8c8c8c8, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc8c8c8c8c8c8c8c8, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafafafafafa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafaf0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfff0fff0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000aaaa0000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff000000000000, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000]]

def level6_8_0 : List (List Nat) := [
  [E 0xaa00aa00aa00aa, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8888888888888888, E 0xaaaaaaaa00000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xccccccccc0c0c0c0, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffffff0fffffff0, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffccffccffccffcc, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffff00ff00],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfff0f0f0fff0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafaaaaafafaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000, E 0xffffffffaaaaaaaa]]

def level6_9_0 : List (List Nat) := [
  [E 0xff00ff00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffffffff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa],
  [E 0x555500005555, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffff0000ffff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0x8888888800000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xa0a00000a0a00000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa88aa88aa88aa88, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaa000000000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xecececececececec, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf000f00000000000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0c0c0c0c0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xf0f0f0f0ffffffff, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level6_9_1 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfaf0faf0faf0faf0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffff0000ffffffff, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcc00cc00],
  [E 0xcccc8888cccc8888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0a0a0f0f0a0a0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def bucket6_9 : List (List Nat) := level6_9_0 ++ (level6_9_1)

def level6_10_0 : List (List Nat) := [
  [E 0xaaaa0000aaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f, E 0x5555555555555555, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x3030303030303030, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x3333333333333333, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xccccc0c0ccccc0c0, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff000000ff000000, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xff00ff00ffffffff, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfff0fff000000000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaa00000000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffffffaaaa],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffccffccff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level6_10_1 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffff00ff00ff00, E 0xffffffff00000000]]

def bucket6_10 : List (List Nat) := level6_10_0 ++ (level6_10_1)

def level6_11_0 : List (List Nat) := [
  [E 0x33333333, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffffffff, E 0xff00ff00ff00ff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000],
  [E 0xffff0000ffff, E 0xff00ff00ff00ff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffffffff00000000],
  [E 0x33333333ffffffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc8c8c8c8c8c8c8c8, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcccccfcfccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff0000000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_12_0 : List (List Nat) := [
  [E 0x55005500550055, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xff00ff00ff00ff, E 0x3333333333333333, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xfff0fff0fff0fff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x5555555555555555, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeeeeeeeecccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafafafafafa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff000000ff000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffffff000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffcccccccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000cccc0000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffc0ffc0ffc0ffc0, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level6_13_0 : List (List Nat) := [
  [E 0xff000000ff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xff00ffffffffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8888888888888888, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccc88888888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfffafffafffafffa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffff3333ffff3333, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xfffffffff0f00000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfafafafafafafafa, E 0xff00ff00ff00ff00, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_14_0 : List (List Nat) := [
  [E 0xf0f0f0f0f0f0f0f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x55555555ffffffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa00aa00aa00aa00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffff00ff00],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0c0c000000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00f000ff00f000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff0f0fffff0f0, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffff000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaaaaaaaaa, E 0xffffffff00000000]]

def level6_15_0 : List (List Nat) := [
  [E 0xaaaa0000aaaa, E 0xffff0000ffff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcc00cc00cc00cc, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xa0a0a0a0a0a0a0a0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaa88888888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafaaaaafafaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xff0fff0fff0fff0f, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xfffffffffcfcfcfc],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xfffffffffffff0f0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xfffff0f0fffff0f0, E 0xffffffff00000000]]

def level6_16_0 : List (List Nat) := [
  [E 0xf0f0f0f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffffffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x555500005555, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f00000f0f0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa88aa88aa88aa88, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccff00ffccff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffff00ffffff00, E 0xffffffff00000000, E 0xffffffffff00ff00],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfaf0faf0faf0faf0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffcccccccccc, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level6_17_0 : List (List Nat) := [
  [E 0xaaaa0000aaaa, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffffffffffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x5555555500000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xccccccccffffffff, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0a0f0a0f0a0f0a0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffff00ff00],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffffccffcc],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfff0fff0ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level6_18_0 : List (List Nat) := [
  [E 0x55555555, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x5555ffff5555ffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8888888888888888, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000],
  [E 0xaa88aa88aa88aa88, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffccffcc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaa00000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0c0f0c0f0c0f0c0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfc00fc00fc00fc00, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffeeffeeffeeffee, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffff33333333]]

def level6_19_0 : List (List Nat) := [
  [E 0xffffffff, E 0xffff0000ffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00],
  [E 0xff00ff00ff00ff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0x5555000055550000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x5555555555555555, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x55ff55ff55ff55ff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeeeeeeee00000000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xf8f8f8f8f8f8f8f8, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaffaaff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffccccffffcccc, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff000000000000, E 0xffff0000ffff0000, E 0xfffff0f0f0f0f0f0, E 0xffffffff00000000]]

def level6_20_0 : List (List Nat) := [
  [E 0xffff0000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffffffff, E 0x3333333333333333, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000],
  [E 0xff000000ff00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffff0000ffff, E 0x3333333333333333, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0x3300330033003300, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xa000a000a000a000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa00aa0000000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccc8888cccc8888, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level6_21_0 : List (List Nat) := [
  [E 0xaaaaaaaa, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffff0000ffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8888888888888888, E 0xaa00aa00aa00aa00, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xaaaaaaaaffffffff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccc0000cccc0000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaaaaaaaaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffff88888888],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff8888ffff8888, E 0xffffffff00000000]]

def level6_22_0 : List (List Nat) := [
  [E 0x8888888888888888, E 0xaaaaaaaaaaaaaaaa, E 0xcccc0000cccc0000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaa0000aaaa0000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaa88888888, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeecceecceecceecc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf000f000f000f000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffcccccccccccc, E 0xffffffff00000000]]

def level6_23_0 : List (List Nat) := [
  [E 0x5500550055005500, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x5f5f5f5f5f5f5f5f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xaaaaffffaaaaffff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0c0c0f0f0c0c0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xfffffffffafafafa],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaa00000000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000, E 0xffffffffffffaaaa]]

def level6_24_0 : List (List Nat) := [
  [E 0xf0f0f0f0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xa0a0a0a0a0a0a0a, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x7777777777777777, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccc00000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffccffccff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xcfcfcfcfcfcfcfcf, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0c0c0c0c0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccccccc],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f00000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfcfcfcfcfc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff0000000000, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffff00ff00],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff0f0ffff0000, E 0xffffffff00000000]]

def level6_25_0 : List (List Nat) := [
  [E 0xff00ff00000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaa00aaaaaa00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeeeecccceeeecccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00cc00ff00cc00, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccccccffcccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffcc00000000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffccffcc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffffff0000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffffffff00],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafafafafafa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_26_0 : List (List Nat) := [
  [E 0x2222222222222222, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8888888888888888, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffccffcc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8888888888888888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaaa0aaa0aaa0aaa0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xbbbbbbbbbbbbbbbb, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccc0000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafa0000fafa0000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff000000ff000000, E 0xff00ff00ff00ff00, E 0xfff0f0f0fff0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffcccccccccccc, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f00000f0f00000, E 0xf0f0f0f0f0f0f0f0, E 0xfafaaaaafafaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaaaaaffaaaaaa, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level6_27_0 : List (List Nat) := [
  [E 0xff00ff00ff00ff, E 0x5555555555555555, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0f0f0f0f0f, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xaaffaaffaaffaaff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0c0c0c0c0c0c0, E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfffff0f0ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffeeeeffffeeee, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xfffffffff000f000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafafafafafa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffaaaaaaaa],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xfffff0f0fffff0f0, E 0xffffffff00000000]]

def level6_28_0 : List (List Nat) := [
  [E 0x3333000033330000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8800880088008800, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xa0a0a0a000000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xa0a0a0a0a0a0a0a0, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaa000000aa000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaa0a0aaaaa0a0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xfffffffff0f0f0f0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffc0c0ffffc0c0, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffff00ff00ff00, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_29_0 : List (List Nat) := [
  [E 0xffffffff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0x555500005555, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xff00ff00ff00ff, E 0xf0f0f0f0f0f0f0f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaa00aa00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffa0ffa0ffa0ffa0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffcccc00000000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffff00ff00ff],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f000000000, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccccccffcccccc, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_30_0 : List (List Nat) := [
  [E 0xf000f000f000f0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xa8a8a8a8a8a8a8a8, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaa88888888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccccccc],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccc00cccccc00, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccc00000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfc00000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffc0ffc0ffc0ffc0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfff00000fff00000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffff5555ffff5555, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000, E 0xffffffffff00ff00]]

def level6_31_0 : List (List Nat) := [
  [E 0xff00ff00ff00ff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa00aa00aa00aa00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff000000ff000000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa00aa00aa00aa00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa00aa00aa00aa00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xfaf0faf0faf0faf0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaa00000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaa0000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0c0c0c0c0c0c0, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffc0ffc0ffc0ffc0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xccc0ccc0ccc0ccc0, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xdddddddddddddddd, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfaaafaaafaaafaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcfc0000fcfc0000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00cc00cc00, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level6_31_1 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff0f000000000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccccccc],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff000000000000, E 0xffff0000ffff0000, E 0xffffff00ff00ff00, E 0xffffffff00000000]]

def bucket6_31 : List (List Nat) := level6_31_0 ++ (level6_31_1)

def level6_32_0 : List (List Nat) := [
  [E 0xffff00000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf000f000f000f00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0fffff0f0fffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x5555555555555555, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0x8888888888888888, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccccccc],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xe0e0e0e0e0e0e0e0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xf5f5f5f5f5f5f5f5, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaff00ffaaff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaffaa00000000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaffaaffaaffaa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffffcfcfffffcfc, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffccffcc, E 0xffff0000ffff0000, E 0xffffccccffffcccc, E 0xffffffff00000000]]

def level6_32_1 : List (List Nat) := [
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffccccffffcccc, E 0xffffffff00000000]]

def bucket6_32 : List (List Nat) := level6_32_0 ++ (level6_32_1)

def level6_33_0 : List (List Nat) := [
  [E 0xaaaa0000aaaa, E 0xffff0000ffff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffffff00000000],
  [E 0xf000f000f000f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcc88cc88cc88cc88, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeeeeeeeeeeeeeeee, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xf3f3f3f3f3f3f3f3, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfa00fa00fa00fa00, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfcf0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaaaaaffaaaaaa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000f0f00000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ff000000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffffafafffffafa, E 0xffffffff00000000]]

def level6_33_1 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffff00ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffff00ffffff00, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffa0a0a0a0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffffaaffaa]]

def bucket6_33 : List (List Nat) := level6_33_0 ++ (level6_33_1)

def level6_34_0 : List (List Nat) := [
  [E 0xffff0000ffff, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcc00cc00cc00cc00, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeeee0000eeee0000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f00000f0f00000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xf0fff0fff0fff0ff, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff000000ff000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff0f0f0f0f0f0, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffc0c0c0c0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccc0000],
  [E 0xcccc0000cccc0000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_35_0 : List (List Nat) := [
  [E 0xffffffff, E 0x5555555555555555, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000],
  [E 0xffff0000ffff, E 0x5555555555555555, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffffff00000000],
  [E 0xaaaa0000aaaa0000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0c0c0c0c0c0c0, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeeeeeeeeaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00aa00ff00aa00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xff00ffffff00ffff, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfff0fff0ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffcc00ffffcc00, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffff0000000000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffaaffffffaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffaa00aa00]]

def level6_35_1 : List (List Nat) := [
  [E 0xcccccccccccccccc, E 0xeeeeaaaaeeeeaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf000f000f000f000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff000000000000, E 0xffff0000ffff0000, E 0xffffaaaaaaaaaaaa, E 0xffffffff00000000]]

def bucket6_35 : List (List Nat) := level6_35_0 ++ (level6_35_1)

def level6_36_0 : List (List Nat) := [
  [E 0xcccc0000cccc, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xc0c0c0c0c0c0c0c, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x3333333333333333, E 0x5555555555555555, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x3333333333333333, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x4444444444444444, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8888888888888888, E 0xaaaaaaaaaaaaaaaa, E 0xc0c0c0c0c0c0c0c0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f000f0f0f000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xff55ff55ff55ff55, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaa0000ffaa0000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffff0f0fffff0f0f, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaa00ffffaa00, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_36_1 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffeeeeeeee],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xfffffffff0f0f0f0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffff00ff00]]

def bucket6_36 : List (List Nat) := level6_36_0 ++ (level6_36_1)

def level6_37_0 : List (List Nat) := [
  [E 0xffffffff, E 0xf0f0f0f0f0f0f0f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000],
  [E 0xf0f00000f0f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffff0000ffff, E 0xf0f0f0f0f0f0f0f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffffffff00000000],
  [E 0x5050505050505050, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xee00ee00ee00ee00, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcf0fcf0fcf0fcf0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaffaaaaaaaaaa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfff0ff00fff0ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff000000000000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffff5555ffff5555, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffffff000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfcfcfcfcfc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_38_0 : List (List Nat) := [
  [E 0xf0f0f0f0f0f0f0f, E 0x3333333333333333, E 0xaaaaaaaaaaaaaaaa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8888000088880000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc000c000c000c000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcc00cc0000000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0000000f0000000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0000000000000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00000000000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffcc0000ffcc0000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffaaaaaaaa],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xfffffffffff0fff0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffccccffffcccc, E 0xffffffff00000000, E 0xffffffffcccccccc],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffccffcc, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level6_38_1 : List (List Nat) := [
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000, E 0xffffffffffff0000]]

def bucket6_38 : List (List Nat) := level6_38_0 ++ (level6_38_1)

def level6_39_0 : List (List Nat) := [
  [E 0xffffffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000],
  [E 0xffff0000ffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffffff00000000],
  [E 0x3f3f3f3f3f3f3f3f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcc000000cc000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccc8888cccc8888, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xccffccffccffccff, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0a0a0f0f0a0a0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xff88ff88ff88ff88, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff000fffff000, E 0xffffffff00000000]]

def level6_40_0 : List (List Nat) := [
  [E 0xff00ff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x3333333333333333, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaa8888aaaa8888, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0c0c0c0c0c0c0, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff0f0fffff0f0, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeaeaeaeaeaeaeaea, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffff00ffffff00ff, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffff0000ffff],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffaaaa0000],
  [E 0xcccc0000cccc0000, E 0xcccccccccccccccc, E 0xeeeeaaaaeeeeaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffeeeeffffeeee, E 0xffffffff00000000]]

def level6_41_0 : List (List Nat) := [
  [E 0xcccccccc, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x505050505050505, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x3333333300000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x8080808080808080, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f000f000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff0000000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffff55555555],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfffff0f0fffff0f0, E 0xffffffff00000000, E 0xffffffffffff0000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff0f0f0f0f0f0, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff0f0fffff0f0, E 0xffffffff00000000, E 0xfffffffff0f0f0f0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff0000000000, E 0xff00ff00ff00ff00, E 0xffccffcccccccccc, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level6_42_0 : List (List Nat) := [
  [E 0x333300003333, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x303030303030303, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xf0f0f0fffffffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x1111111111111111, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0c0c0c0c0c0c0, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffccccffffcccc, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeeeeaaaaeeeeaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfffff0f0ffff0000, E 0xffffffff00000000]]

def level7_0_0 : List (List Nat) := [
  [E 0xf0f0f0f0f0f0f0f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x3333333333333333, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x5555555555555555, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcc00cc00cc00cc00, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccc00000000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfafafafafafafafa, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffaaffaaffaaffaa, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xfff0fff0fff0fff0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffccccffffcccc, E 0xffffffff00000000]]

def level7_1_0 : List (List Nat) := [
  [E 0x3333333333333333, E 0xaaaaaaaaaaaaaaaa, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaa00aa00aa00aa00, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaa00000000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf000f000f000f000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f000000000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff000000ff000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffccffccffccffcc, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def level7_2_0 : List (List Nat) := [
  [E 0xff00ff00ff00ff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xfffff0f0fffff0f0, E 0xffffffff00000000]]

def level7_3_0 : List (List Nat) := [
  [E 0xff00ff00ff00ff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaa0000aaaa0000, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xc0c0c0c0c0c0c0c0, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f00000f0f00000, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xfcfcfcfcfcfcfcfc, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffaaaaaaaa],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xfffffffff0f0f0f0],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffff00ff00]]

def level7_4_0 : List (List Nat) := [
  [E 0xf0f0f0f0f0f0f0f, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0x5555555555555555, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xa0a0a0a0a0a0a0a0, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffcccccccc]]

def level7_5_0 : List (List Nat) := [
  [E 0x8888888888888888, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xeeeeeeeeeeeeeeee, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffff00ffffff00, E 0xffffffff00000000],
  [E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffaaaaffffaaaa, E 0xffffffff00000000]]

def level7_6_0 : List (List Nat) := [
  [E 0xffffffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000],
  [E 0xffffffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffff0000ffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xffff0000ffff, E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccc0000cccc0000, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff0000000000, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff000000000000, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000],
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000, E 0xffffffffffff0000]]

def level8_0_0 : List (List Nat) := [
  [E 0xaaaaaaaaaaaaaaaa, E 0xcccccccccccccccc, E 0xf0f0f0f0f0f0f0f0, E 0xff00ff00ff00ff00, E 0xffff0000ffff0000, E 0xffffffff00000000]]

def parts : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 7
  | 5 => 43
  | 6 => 43
  | 7 => 7
  | 8 => 1
  | _ => 1

def groups : Nat → List (List (List Nat))
  | 0 => [[]]
  | 1 => [[]]
  | 2 => [[]]
  | 3 => [[]]
  | 4 => [level4_0_0, level4_1_0, level4_2_0, level4_3_0, level4_4_0, level4_5_0, level4_6_0]
  | 5 => [level5_0_0, level5_1_0, level5_2_0, level5_3_0, level5_4_0, level5_5_0, level5_6_0, level5_7_0, level5_8_0, level5_9_0, level5_10_0, level5_11_0, level5_12_0, level5_13_0, level5_14_0, level5_15_0, bucket5_16, level5_17_0, level5_18_0, level5_19_0, level5_20_0, level5_21_0, level5_22_0, level5_23_0, level5_24_0, level5_25_0, level5_26_0, level5_27_0, level5_28_0, level5_29_0, level5_30_0, level5_31_0, level5_32_0, level5_33_0, level5_34_0, level5_35_0, level5_36_0, level5_37_0, level5_38_0, level5_39_0, level5_40_0, level5_41_0, level5_42_0]
  | 6 => [level6_0_0, bucket6_1, level6_2_0, level6_3_0, level6_4_0, level6_5_0, level6_6_0, level6_7_0, level6_8_0, bucket6_9, bucket6_10, level6_11_0, level6_12_0, level6_13_0, level6_14_0, level6_15_0, level6_16_0, level6_17_0, level6_18_0, level6_19_0, level6_20_0, level6_21_0, level6_22_0, level6_23_0, level6_24_0, level6_25_0, level6_26_0, level6_27_0, level6_28_0, level6_29_0, level6_30_0, bucket6_31, bucket6_32, bucket6_33, level6_34_0, bucket6_35, bucket6_36, level6_37_0, bucket6_38, level6_39_0, level6_40_0, level6_41_0, level6_42_0]
  | 7 => [level7_0_0, level7_1_0, level7_2_0, level7_3_0, level7_4_0, level7_5_0, level7_6_0]
  | 8 => [level8_0_0]
  | _ => []

def states (s : Nat) : List (List Nat) := (groups s).flatten

def fingerprint (ws : List Nat) : Nat :=
  ws.foldl (fun a w => a + (w ^^^ (w >>> 9))) 0

def groupFor (s : Nat) (ws : List Nat) : List (List Nat) :=
  ((groups s)[fingerprint ws % parts s]?).getD []

theorem memGroup (s : Nat) (ys zs : List Nat) (h : zs ∈ groupFor s ys) : zs ∈ states s := by
  unfold groupFor at h
  cases he : (groups s)[fingerprint ys % parts s]? with
  | none => simp [he] at h
  | some l =>
    have hz : zs ∈ l := by simpa [he] using h
    exact List.mem_flatten.2 ⟨l, List.mem_of_getElem? he, hz⟩

def containsPerm (level : List (List Nat)) (ws : List Nat) : Bool :=
  level.any (fun ys => ws.isPerm ys)

def closes : Nat → List Nat → Bool
  | 0, ws => !(ws == [target])
  | s + 1, ws =>
    !(nextD dom (s + 2 - ws.length) ws
      (fun ys => coversP pairs s ys && !(containsPerm (groupFor s ys) ys)))

theorem validPairs :
    pairs.all (fun p => dom.testBit p.1 && dom.testBit p.2 &&
      !target.testBit p.1 && target.testBit p.2) = true := by
  decide +kernel

theorem states0_checked : ∀ ws ∈ states 0, closes 0 ws = true := by
  intro ws hw
  obtain ⟨g, hg, hin⟩ := List.mem_flatten.1 hw
  change g ∈ [[]] at hg
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    cases hin
  cases hg

theorem states1_checked : ∀ ws ∈ states 1, closes 1 ws = true := by
  intro ws hw
  obtain ⟨g, hg, hin⟩ := List.mem_flatten.1 hw
  change g ∈ [[]] at hg
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    cases hin
  cases hg

theorem states2_checked : ∀ ws ∈ states 2, closes 2 ws = true := by
  intro ws hw
  obtain ⟨g, hg, hin⟩ := List.mem_flatten.1 hw
  change g ∈ [[]] at hg
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    cases hin
  cases hg

theorem states3_checked : ∀ ws ∈ states 3, closes 3 ws = true := by
  intro ws hw
  obtain ⟨g, hg, hin⟩ := List.mem_flatten.1 hw
  change g ∈ [[]] at hg
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    cases hin
  cases hg

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level4_0_0_checked : ∀ ws ∈ level4_0_0, closes 4 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level4_1_0_checked : ∀ ws ∈ level4_1_0, closes 4 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level4_2_0_checked : ∀ ws ∈ level4_2_0, closes 4 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level4_3_0_checked : ∀ ws ∈ level4_3_0, closes 4 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level4_4_0_checked : ∀ ws ∈ level4_4_0, closes 4 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level4_5_0_checked : ∀ ws ∈ level4_5_0, closes 4 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level4_6_0_checked : ∀ ws ∈ level4_6_0, closes 4 ws = true := by
  decide +kernel

theorem states4_checked : ∀ ws ∈ states 4, closes 4 ws = true := by
  intro ws hw
  obtain ⟨g, hg, hin⟩ := List.mem_flatten.1 hw
  change g ∈ [level4_0_0, level4_1_0, level4_2_0, level4_3_0, level4_4_0, level4_5_0, level4_6_0] at hg
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level4_0_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level4_1_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level4_2_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level4_3_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level4_4_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level4_5_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level4_6_0_checked ws hin
  cases hg

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_0_0_checked : ∀ ws ∈ level5_0_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_1_0_checked : ∀ ws ∈ level5_1_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_2_0_checked : ∀ ws ∈ level5_2_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_3_0_checked : ∀ ws ∈ level5_3_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_4_0_checked : ∀ ws ∈ level5_4_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_5_0_checked : ∀ ws ∈ level5_5_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_6_0_checked : ∀ ws ∈ level5_6_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_7_0_checked : ∀ ws ∈ level5_7_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_8_0_checked : ∀ ws ∈ level5_8_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_9_0_checked : ∀ ws ∈ level5_9_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_10_0_checked : ∀ ws ∈ level5_10_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_11_0_checked : ∀ ws ∈ level5_11_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_12_0_checked : ∀ ws ∈ level5_12_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_13_0_checked : ∀ ws ∈ level5_13_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_14_0_checked : ∀ ws ∈ level5_14_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_15_0_checked : ∀ ws ∈ level5_15_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_16_0_checked : ∀ ws ∈ level5_16_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_16_1_checked : ∀ ws ∈ level5_16_1, closes 5 ws = true := by
  decide +kernel

theorem bucket5_16_checked : ∀ ws ∈ bucket5_16, closes 5 ws = true := by
  intro ws hw
  rcases List.mem_append.1 hw with h | hw
  · exact level5_16_0_checked ws h
  exact level5_16_1_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_17_0_checked : ∀ ws ∈ level5_17_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_18_0_checked : ∀ ws ∈ level5_18_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_19_0_checked : ∀ ws ∈ level5_19_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_20_0_checked : ∀ ws ∈ level5_20_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_21_0_checked : ∀ ws ∈ level5_21_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_22_0_checked : ∀ ws ∈ level5_22_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_23_0_checked : ∀ ws ∈ level5_23_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_24_0_checked : ∀ ws ∈ level5_24_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_25_0_checked : ∀ ws ∈ level5_25_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_26_0_checked : ∀ ws ∈ level5_26_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_27_0_checked : ∀ ws ∈ level5_27_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_28_0_checked : ∀ ws ∈ level5_28_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_29_0_checked : ∀ ws ∈ level5_29_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_30_0_checked : ∀ ws ∈ level5_30_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_31_0_checked : ∀ ws ∈ level5_31_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_32_0_checked : ∀ ws ∈ level5_32_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_33_0_checked : ∀ ws ∈ level5_33_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_34_0_checked : ∀ ws ∈ level5_34_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_35_0_checked : ∀ ws ∈ level5_35_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_36_0_checked : ∀ ws ∈ level5_36_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_37_0_checked : ∀ ws ∈ level5_37_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_38_0_checked : ∀ ws ∈ level5_38_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_39_0_checked : ∀ ws ∈ level5_39_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_40_0_checked : ∀ ws ∈ level5_40_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_41_0_checked : ∀ ws ∈ level5_41_0, closes 5 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level5_42_0_checked : ∀ ws ∈ level5_42_0, closes 5 ws = true := by
  decide +kernel

theorem states5_checked : ∀ ws ∈ states 5, closes 5 ws = true := by
  intro ws hw
  obtain ⟨g, hg, hin⟩ := List.mem_flatten.1 hw
  change g ∈ [level5_0_0, level5_1_0, level5_2_0, level5_3_0, level5_4_0, level5_5_0, level5_6_0, level5_7_0, level5_8_0, level5_9_0, level5_10_0, level5_11_0, level5_12_0, level5_13_0, level5_14_0, level5_15_0, bucket5_16, level5_17_0, level5_18_0, level5_19_0, level5_20_0, level5_21_0, level5_22_0, level5_23_0, level5_24_0, level5_25_0, level5_26_0, level5_27_0, level5_28_0, level5_29_0, level5_30_0, level5_31_0, level5_32_0, level5_33_0, level5_34_0, level5_35_0, level5_36_0, level5_37_0, level5_38_0, level5_39_0, level5_40_0, level5_41_0, level5_42_0] at hg
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_0_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_1_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_2_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_3_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_4_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_5_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_6_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_7_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_8_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_9_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_10_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_11_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_12_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_13_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_14_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_15_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact bucket5_16_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_17_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_18_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_19_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_20_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_21_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_22_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_23_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_24_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_25_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_26_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_27_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_28_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_29_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_30_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_31_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_32_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_33_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_34_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_35_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_36_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_37_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_38_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_39_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_40_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_41_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level5_42_0_checked ws hin
  cases hg

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_0_0_checked : ∀ ws ∈ level6_0_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_1_0_checked : ∀ ws ∈ level6_1_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_1_1_checked : ∀ ws ∈ level6_1_1, closes 6 ws = true := by
  decide +kernel

theorem bucket6_1_checked : ∀ ws ∈ bucket6_1, closes 6 ws = true := by
  intro ws hw
  rcases List.mem_append.1 hw with h | hw
  · exact level6_1_0_checked ws h
  exact level6_1_1_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_2_0_checked : ∀ ws ∈ level6_2_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_3_0_checked : ∀ ws ∈ level6_3_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_4_0_checked : ∀ ws ∈ level6_4_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_5_0_checked : ∀ ws ∈ level6_5_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_6_0_checked : ∀ ws ∈ level6_6_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_7_0_checked : ∀ ws ∈ level6_7_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_8_0_checked : ∀ ws ∈ level6_8_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_9_0_checked : ∀ ws ∈ level6_9_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_9_1_checked : ∀ ws ∈ level6_9_1, closes 6 ws = true := by
  decide +kernel

theorem bucket6_9_checked : ∀ ws ∈ bucket6_9, closes 6 ws = true := by
  intro ws hw
  rcases List.mem_append.1 hw with h | hw
  · exact level6_9_0_checked ws h
  exact level6_9_1_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_10_0_checked : ∀ ws ∈ level6_10_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_10_1_checked : ∀ ws ∈ level6_10_1, closes 6 ws = true := by
  decide +kernel

theorem bucket6_10_checked : ∀ ws ∈ bucket6_10, closes 6 ws = true := by
  intro ws hw
  rcases List.mem_append.1 hw with h | hw
  · exact level6_10_0_checked ws h
  exact level6_10_1_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_11_0_checked : ∀ ws ∈ level6_11_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_12_0_checked : ∀ ws ∈ level6_12_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_13_0_checked : ∀ ws ∈ level6_13_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_14_0_checked : ∀ ws ∈ level6_14_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_15_0_checked : ∀ ws ∈ level6_15_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_16_0_checked : ∀ ws ∈ level6_16_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_17_0_checked : ∀ ws ∈ level6_17_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_18_0_checked : ∀ ws ∈ level6_18_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_19_0_checked : ∀ ws ∈ level6_19_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_20_0_checked : ∀ ws ∈ level6_20_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_21_0_checked : ∀ ws ∈ level6_21_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_22_0_checked : ∀ ws ∈ level6_22_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_23_0_checked : ∀ ws ∈ level6_23_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_24_0_checked : ∀ ws ∈ level6_24_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_25_0_checked : ∀ ws ∈ level6_25_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_26_0_checked : ∀ ws ∈ level6_26_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_27_0_checked : ∀ ws ∈ level6_27_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_28_0_checked : ∀ ws ∈ level6_28_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_29_0_checked : ∀ ws ∈ level6_29_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_30_0_checked : ∀ ws ∈ level6_30_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_31_0_checked : ∀ ws ∈ level6_31_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_31_1_checked : ∀ ws ∈ level6_31_1, closes 6 ws = true := by
  decide +kernel

theorem bucket6_31_checked : ∀ ws ∈ bucket6_31, closes 6 ws = true := by
  intro ws hw
  rcases List.mem_append.1 hw with h | hw
  · exact level6_31_0_checked ws h
  exact level6_31_1_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_32_0_checked : ∀ ws ∈ level6_32_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_32_1_checked : ∀ ws ∈ level6_32_1, closes 6 ws = true := by
  decide +kernel

theorem bucket6_32_checked : ∀ ws ∈ bucket6_32, closes 6 ws = true := by
  intro ws hw
  rcases List.mem_append.1 hw with h | hw
  · exact level6_32_0_checked ws h
  exact level6_32_1_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_33_0_checked : ∀ ws ∈ level6_33_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_33_1_checked : ∀ ws ∈ level6_33_1, closes 6 ws = true := by
  decide +kernel

theorem bucket6_33_checked : ∀ ws ∈ bucket6_33, closes 6 ws = true := by
  intro ws hw
  rcases List.mem_append.1 hw with h | hw
  · exact level6_33_0_checked ws h
  exact level6_33_1_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_34_0_checked : ∀ ws ∈ level6_34_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_35_0_checked : ∀ ws ∈ level6_35_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_35_1_checked : ∀ ws ∈ level6_35_1, closes 6 ws = true := by
  decide +kernel

theorem bucket6_35_checked : ∀ ws ∈ bucket6_35, closes 6 ws = true := by
  intro ws hw
  rcases List.mem_append.1 hw with h | hw
  · exact level6_35_0_checked ws h
  exact level6_35_1_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_36_0_checked : ∀ ws ∈ level6_36_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_36_1_checked : ∀ ws ∈ level6_36_1, closes 6 ws = true := by
  decide +kernel

theorem bucket6_36_checked : ∀ ws ∈ bucket6_36, closes 6 ws = true := by
  intro ws hw
  rcases List.mem_append.1 hw with h | hw
  · exact level6_36_0_checked ws h
  exact level6_36_1_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_37_0_checked : ∀ ws ∈ level6_37_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_38_0_checked : ∀ ws ∈ level6_38_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_38_1_checked : ∀ ws ∈ level6_38_1, closes 6 ws = true := by
  decide +kernel

theorem bucket6_38_checked : ∀ ws ∈ bucket6_38, closes 6 ws = true := by
  intro ws hw
  rcases List.mem_append.1 hw with h | hw
  · exact level6_38_0_checked ws h
  exact level6_38_1_checked ws hw

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_39_0_checked : ∀ ws ∈ level6_39_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_40_0_checked : ∀ ws ∈ level6_40_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_41_0_checked : ∀ ws ∈ level6_41_0, closes 6 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level6_42_0_checked : ∀ ws ∈ level6_42_0, closes 6 ws = true := by
  decide +kernel

theorem states6_checked : ∀ ws ∈ states 6, closes 6 ws = true := by
  intro ws hw
  obtain ⟨g, hg, hin⟩ := List.mem_flatten.1 hw
  change g ∈ [level6_0_0, bucket6_1, level6_2_0, level6_3_0, level6_4_0, level6_5_0, level6_6_0, level6_7_0, level6_8_0, bucket6_9, bucket6_10, level6_11_0, level6_12_0, level6_13_0, level6_14_0, level6_15_0, level6_16_0, level6_17_0, level6_18_0, level6_19_0, level6_20_0, level6_21_0, level6_22_0, level6_23_0, level6_24_0, level6_25_0, level6_26_0, level6_27_0, level6_28_0, level6_29_0, level6_30_0, bucket6_31, bucket6_32, bucket6_33, level6_34_0, bucket6_35, bucket6_36, level6_37_0, bucket6_38, level6_39_0, level6_40_0, level6_41_0, level6_42_0] at hg
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_0_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact bucket6_1_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_2_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_3_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_4_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_5_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_6_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_7_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_8_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact bucket6_9_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact bucket6_10_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_11_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_12_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_13_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_14_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_15_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_16_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_17_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_18_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_19_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_20_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_21_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_22_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_23_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_24_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_25_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_26_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_27_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_28_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_29_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_30_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact bucket6_31_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact bucket6_32_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact bucket6_33_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_34_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact bucket6_35_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact bucket6_36_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_37_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact bucket6_38_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_39_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_40_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_41_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level6_42_0_checked ws hin
  cases hg

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level7_0_0_checked : ∀ ws ∈ level7_0_0, closes 7 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level7_1_0_checked : ∀ ws ∈ level7_1_0, closes 7 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level7_2_0_checked : ∀ ws ∈ level7_2_0, closes 7 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level7_3_0_checked : ∀ ws ∈ level7_3_0, closes 7 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level7_4_0_checked : ∀ ws ∈ level7_4_0, closes 7 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level7_5_0_checked : ∀ ws ∈ level7_5_0, closes 7 ws = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level7_6_0_checked : ∀ ws ∈ level7_6_0, closes 7 ws = true := by
  decide +kernel

theorem states7_checked : ∀ ws ∈ states 7, closes 7 ws = true := by
  intro ws hw
  obtain ⟨g, hg, hin⟩ := List.mem_flatten.1 hw
  change g ∈ [level7_0_0, level7_1_0, level7_2_0, level7_3_0, level7_4_0, level7_5_0, level7_6_0] at hg
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level7_0_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level7_1_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level7_2_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level7_3_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level7_4_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level7_5_0_checked ws hin
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level7_6_0_checked ws hin
  cases hg

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem level8_0_0_checked : ∀ ws ∈ level8_0_0, closes 8 ws = true := by
  decide +kernel

theorem states8_checked : ∀ ws ∈ states 8, closes 8 ws = true := by
  intro ws hw
  obtain ⟨g, hg, hin⟩ := List.mem_flatten.1 hw
  change g ∈ [level8_0_0] at hg
  rcases List.mem_cons.1 hg with he | hg
  · subst g
    exact level8_0_0_checked ws hin
  cases hg

theorem allChecked : ∀ k ≤ 8, ∀ ws ∈ states k, closes k ws = true := by
  intro k hk
  interval_cases k
  · exact states0_checked
  · exact states1_checked
  · exact states2_checked
  · exact states3_checked
  · exact states4_checked
  · exact states5_checked
  · exact states6_checked
  · exact states7_checked
  · exact states8_checked

theorem noRunListed :
    ∀ s ≤ 8, ∀ ws ∈ states s, ¬ RunD dom target s ws := by
  intro s
  induction s with
  | zero =>
    intro _ ws hw hr
    have h := allChecked 0 (by decide) ws hw
    simp [closes, zero_done hr rfl] at h
  | succ s ih =>
    intro hs ws hw hr
    have hn : ∀ ys, RunD dom target s ys →
        (coversP pairs s ys && !(containsPerm (groupFor s ys) ys)) = true := by
      intro ys hy
      have hc := coversP_ok (d := dom) (T := threshold) (by decide) pairs validPairs hy
      have hno : containsPerm (groupFor s ys) ys = false := by
        cases h : containsPerm (groupFor s ys) ys with
        | false => rfl
        | true =>
          obtain ⟨zs, hz, hp⟩ := List.any_eq_true.1 h
          exact False.elim (ih (by omega) zs (memGroup s ys zs hz) (Run.perm (List.isPerm_iff.1 hp) hy))
      simp [hc, hno]
    have hnext := nextD_complete hr s rfl ws (List.Perm.refl _) _ hn
    have h := allChecked (s + 1) hs ws hw
    simp only [closes, hnext, Bool.not_true, Bool.false_eq_true] at h

theorem initialListed (s : Nat) (lo : 5 ≤ s) (hi : s ≤ 8) : inputs ∈ states s := by
  interval_cases s <;> decide +kernel

theorem properInputs : ∀ ws ∈ inputs.sublists, ws ≠ inputs →
    unorientedCov pairs ws = false := by
  decide +kernel

theorem noThresholdCircuit : Lower dom xs threshold 9 := by
  intro p bank hReach hOut
  by_contra! hsmall
  have hnc : ¬ IsConst dom threshold := by
    have h : isConstB dom threshold = false := by decide
    intro hc
    rw [(isConstB_iff _ _).2 hc] at h
    contradiction
  obtain ⟨s, ws, hsp, hn, hw, hr⟩ :=
    reach_to_run (d := dom) (by decide) hnc hReach hOut
  change RunD dom target s ws at hr
  obtain ⟨ys, hsub, hperm⟩ : ∃ ys, ys.Sublist inputs ∧ ws.Perm ys := by
    refine ⟨inputs.filter (fun w => decide (w ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hn
      (List.Nodup.filter _ (by decide : inputs.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hw x hx, hx⟩, fun hx => hx.2⟩
  have hrun := Run.perm hperm hr
  by_cases heq : ys = inputs
  · subst ys
    have hlen := run_len hrun
    change 6 ≤ s + 1 at hlen
    exact noRunListed s (by omega) inputs (initialListed s (by omega) (by omega)) hrun
  · have hcov := unorientedCov_ok (d := dom) (T := threshold) (by decide) pairs validPairs hrun
    have hbad := properInputs ys (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad
    contradiction

def thresholdFn (x : Fin 6 → Bool) : Bool := (18446738546082482304 : Nat).testBit (tableIndex x)

set_option maxRecDepth 40000 in
theorem thresholdTable : ∀ r : Fin 256, threshold.testBit r.val = thresholdFn (pt r.val) := by
  decide +kernel

theorem thresholdLower : ∀ t, HasCircuitSize 6 thresholdFn t → 9 ≤ t :=
  lower_to_circuit thresholdFn threshold 9 thresholdTable noThresholdCircuit

end Leaf6_fffffaf8ffc08880_9

def row {n : ℕ} (r : ℕ) (i : Fin n) : Bool := r.testBit i.val

theorem weaken {n s t : ℕ} {f : (Fin n → Bool) → Bool}
    (h : HasCircuitSize n f s) (hst : s ≤ t) : HasCircuitSize n f t := by
  obtain ⟨c, hf, hs, he⟩ := h
  exact ⟨c, hf, hs.trans hst, he⟩

def f0 (x : Fin 7 → Bool) : Bool := (18446744073708437440 * 2 ^ 64 + 18446726484757364736 : ℕ).testBit (tableIndex x)

def order0 (i : Fin 7) : Fin 7 := ![6, 0, 1, 2, 3, 4, 5] i

def moved0 (x : Fin 7 → Bool) : Bool := f0 (x ∘ order0)

theorem dep0 : ∃ x : Fin 7 → Bool, moved0 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ moved0 x :=
  ⟨row 40, by decide +kernel⟩

theorem nc0_0 : ∃ x y : Fin 6 → Bool, moved0 (Fin.snoc x false) ≠ moved0 (Fin.snoc y false) :=
  ⟨row 0, row 7, by decide +kernel⟩

def f1 (x : Fin 6 → Bool) : Bool := (18446738546082482304 : ℕ).testBit (tableIndex x)

theorem lower1 (s : ℕ) (h : HasCircuitSize 6 f1 s) : 9 ≤ s :=
  Leaf6_fffffaf8ffc08880_9.thresholdLower s h

set_option maxRecDepth 40000 in
theorem eq0_0 : ∀ x : Fin 6 → Bool, moved0 (Fin.snoc x false) = f1 x := by decide +kernel

theorem nc0_1 : ∃ x y : Fin 6 → Bool, moved0 (Fin.snoc x true) ≠ moved0 (Fin.snoc y true) :=
  ⟨row 0, row 7, by decide +kernel⟩

def f2 (x : Fin 6 → Bool) : Bool := (18446744043640621184 : ℕ).testBit (tableIndex x)

def order2 (i : Fin 6) : Fin 6 := ![5, 0, 1, 2, 3, 4] i

def moved2 (x : Fin 6 → Bool) : Bool := f2 (x ∘ order2)

theorem dep2 : ∃ x : Fin 6 → Bool, moved2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ moved2 x :=
  ⟨row 3, by decide +kernel⟩

theorem nc2_0 : ∃ x y : Fin 5 → Bool, moved2 (Fin.snoc x false) ≠ moved2 (Fin.snoc y false) :=
  ⟨row 0, row 11, by decide +kernel⟩

def f3 (x : Fin 5 → Bool) : Bool := (4294768640 : ℕ).testBit (tableIndex x)

def order3 (i : Fin 5) : Fin 5 := ![4, 0, 1, 2, 3] i

def moved3 (x : Fin 5 → Bool) : Bool := f3 (x ∘ order3)

theorem dep3 : ∃ x : Fin 5 → Bool, moved3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ moved3 x :=
  ⟨row 5, by decide +kernel⟩

theorem nc3_0 : ∃ x y : Fin 4 → Bool, moved3 (Fin.snoc x false) ≠ moved3 (Fin.snoc y false) :=
  ⟨row 0, row 6, by decide +kernel⟩

def f4 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

theorem lower4 (s : ℕ) (h : HasCircuitSize 4 f4 s) : 5 ≤ s :=
  Leaf4_fec0_5.thresholdLower s h

set_option maxRecDepth 40000 in
theorem eq3_0 : ∀ x : Fin 4 → Bool, moved3 (Fin.snoc x false) = f4 x := by decide +kernel

theorem nc3_1 : ∃ x y : Fin 4 → Bool, moved3 (Fin.snoc x true) ≠ moved3 (Fin.snoc y true) :=
  ⟨row 0, row 5, by decide +kernel⟩

def f5 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)

theorem lower5 (s : ℕ) (h : HasCircuitSize 4 f5 s) : 5 ≤ s :=
  Leaf4_fee0_5.thresholdLower s h

set_option maxRecDepth 40000 in
theorem eq3_1 : ∀ x : Fin 4 → Bool, moved3 (Fin.snoc x true) = f5 x := by decide +kernel

theorem lower3 (s : ℕ) (h : HasCircuitSize 5 f3 s) : 7 ≤ s := by
  by_contra! hsmall
  have hc : HasCircuitSize 5 moved3 6 := Elimination.relabel_size order3 f3 6 (weaken h (by omega))
  have hn : ∀ b : Bool, ∃ x y : Fin 4 → Bool, moved3 (Fin.snoc x b) ≠ moved3 (Fin.snoc y b) := by
    intro b; cases b
    · exact nc3_0
    · exact nc3_1
  obtain ⟨b, r, hr, hh⟩ := Elimination.gate_elim_two 4 moved3 6 dep3 hn hc
  cases b
  · rw [funext eq3_0] at hh
    have := lower4 r hh
    omega
  · rw [funext eq3_1] at hh
    have := lower5 r hh
    omega

set_option maxRecDepth 40000 in
theorem eq2_0 : ∀ x : Fin 5 → Bool, moved2 (Fin.snoc x false) = f3 x := by decide +kernel

theorem nc2_1 : ∃ x y : Fin 5 → Bool, moved2 (Fin.snoc x true) ≠ moved2 (Fin.snoc y true) :=
  ⟨row 0, row 3, by decide +kernel⟩

def f6 (x : Fin 5 → Bool) : Bool := (4294899880 : ℕ).testBit (tableIndex x)

theorem lower6 (s : ℕ) (h : HasCircuitSize 5 f6 s) : 7 ≤ s :=
  Leaf5_fffef8a8_7.thresholdLower s h

set_option maxRecDepth 40000 in
theorem eq2_1 : ∀ x : Fin 5 → Bool, moved2 (Fin.snoc x true) = f6 x := by decide +kernel

theorem lower2 (s : ℕ) (h : HasCircuitSize 6 f2 s) : 9 ≤ s := by
  by_contra! hsmall
  have hc : HasCircuitSize 6 moved2 8 := Elimination.relabel_size order2 f2 8 (weaken h (by omega))
  have hn : ∀ b : Bool, ∃ x y : Fin 5 → Bool, moved2 (Fin.snoc x b) ≠ moved2 (Fin.snoc y b) := by
    intro b; cases b
    · exact nc2_0
    · exact nc2_1
  obtain ⟨b, r, hr, hh⟩ := Elimination.gate_elim_two 5 moved2 8 dep2 hn hc
  cases b
  · rw [funext eq2_0] at hh
    have := lower3 r hh
    omega
  · rw [funext eq2_1] at hh
    have := lower6 r hh
    omega

set_option maxRecDepth 40000 in
theorem eq0_1 : ∀ x : Fin 6 → Bool, moved0 (Fin.snoc x true) = f2 x := by decide +kernel

theorem lower0 (s : ℕ) (h : HasCircuitSize 7 f0 s) : 11 ≤ s := by
  by_contra! hsmall
  have hc : HasCircuitSize 7 moved0 10 := Elimination.relabel_size order0 f0 10 (weaken h (by omega))
  have hn : ∀ b : Bool, ∃ x y : Fin 6 → Bool, moved0 (Fin.snoc x b) ≠ moved0 (Fin.snoc y b) := by
    intro b; cases b
    · exact nc0_0
    · exact nc0_1
  obtain ⟨b, r, hr, hh⟩ := Elimination.gate_elim_two 6 moved0 10 dep0 hn hc
  cases b
  · rw [funext eq0_0] at hh
    have := lower1 r hh
    omega
  · rw [funext eq0_1] at hh
    have := lower2 r hh
    omega

def circuit : Circuit := ⟨[⟨.and, [2, 3]⟩,
  ⟨.or, [4, 6]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.and, [10, 4]⟩,
  ⟨.or, [11, 3]⟩,
  ⟨.and, [12, 6]⟩,
  ⟨.and, [1, 2]⟩,
  ⟨.or, [13, 14]⟩,
  ⟨.or, [15, 5]⟩,
  ⟨.and, [9, 16]⟩], 17⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 f0 11 :=
  ⟨circuit, by simp [circuit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_113350__k11

theorem PEqualNP.Outside.V_meta_113350__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18446744073708437440 * 2 ^ 64 + 18446726484757364736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18446744073708437440 * 2 ^ 64 + 18446726484757364736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113350__k11.upper, PEqualNP.Outside.V_meta_113350__k11.lower0⟩

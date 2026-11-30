import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

/- Gate elimination, input relabeling and table search adapted from odinfree, open-goat/pequalnp-proofs PR 73804. Apache License 2.0. -/

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.V_meta_94087__k9_aux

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

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end PEqualNP.Outside.V_meta_94087__k9_aux

namespace PEqualNP.Outside.V_meta_94087__k9_aux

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

end PEqualNP.Outside.V_meta_94087__k9_aux

namespace PEqualNP.Outside.V_meta_94087__k9_aux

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

end PEqualNP.Outside.V_meta_94087__k9_aux

namespace PEqualNP.Outside.V_meta_94087__k9_aux.PermInputs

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

end PEqualNP.Outside.V_meta_94087__k9_aux.PermInputs

namespace PEqualNP.Outside.V_meta_94087__k9_aux.TableSearch

open PEqualNP.CircuitLowerBounds

def gt (M : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, [] => M
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => M ^^^ a
  | _, _ => 0

def tstep (M : ℕ) (T : List ℕ) (g : Gate) : List ℕ :=
  T ++ [gt M g.op (g.inputs.map fun i => T.getD i 0)]

def tabs (M : ℕ) (T0 : List ℕ) (gs : List Gate) : List ℕ :=
  gs.foldl (tstep M) T0

def GOk (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem gt_testBit (M p : ℕ) (hM : M.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ)
    (hl : l.length ≤ 2) :
    (gt M op l).testBit p = op.eval (l.map fun t => t.testBit p) := by
  match l, hl with
  | [], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, hM]
  | [a], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, Nat.testBit_xor, hM]
  | [a, b], _ =>
    rcases hop with h | h | h <;> subst h <;>
      simp [gt, GateOp.eval, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor, hM]

theorem getD_map_testBit (T : List ℕ) (p i : ℕ) :
    (T.map fun t => t.testBit p).getD i false = (T.getD i 0).testBit p := by
  rw [show false = (0 : ℕ).testBit p by simp, List.getD_map]

theorem wires_tabs (M p : ℕ) (hM : M.testBit p = true) :
    ∀ (gs : List Gate) (T0 : List ℕ), (∀ g ∈ gs, GOk g) →
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (T0.map fun t => t.testBit p)
        = (tabs M T0 gs).map fun t => t.testBit p := by
  intro gs
  induction gs with
  | nil => intro T0 _; rfl
  | cons g gs ih =>
    intro T0 hok
    have hg := hok g (by simp)
    have e : (T0.map fun t => t.testBit p) ++
        [g.op.eval (g.inputs.map fun i => (T0.map fun t => t.testBit p).getD i false)]
        = (tstep M T0 g).map fun t => t.testBit p := by
      simp only [tstep, List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [gt_testBit M p hM g.op hg.1 _ (by simpa using hg.2), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact getD_map_testBit T0 p i
    simp only [List.foldl_cons]
    rw [e]
    exact ih _ (fun g' hg' => hok g' (by simp [hg']))

def cands (M : ℕ) (S : List ℕ) : List ℕ :=
  M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))

def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => if (nub l).contains a then nub l else a :: nub l

theorem mem_nub (x : ℕ) : ∀ l : List ℕ, x ∈ nub l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [nub]
  | cons a l ih =>
    simp only [nub]
    split
    · rename_i h
      simp only [List.contains_iff_mem] at h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h') <;> [exact (ih.1 h); exact h']
    · simp [ih]

def next (M : ℕ) (S : List ℕ) : List ℕ :=
  nub ((cands M S).filter fun t => !(S.contains t))

def reach (M : ℕ) (good : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, S => (0 :: S).any good
  | k + 1, S => (0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])

theorem cands_mono (M : ℕ) (S S' : List ℕ) (h : ∀ x, x ∈ S → x ∈ S') (t : ℕ)
    (ht : t ∈ cands M S) : t ∈ cands M S' := by
  have h0 : ∀ x, x ∈ (0 :: S) → x ∈ (0 :: S') := by
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · simp [hx]
    · exact List.mem_cons_of_mem _ (h x hx)
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  rcases ht with ht | ht | ((⟨a, ha, e⟩ | ht) | ⟨a, ha, b, hb, e⟩) | ⟨a, ha, b, hb, e⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨a, ?_, e⟩))))
    have := h0 a (by simpa using ha); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ?_))))
    have := h0 t (by simpa using ht); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inr ⟨a, ?_, b, ?_, e⟩)))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this
  · refine Or.inr (Or.inr (Or.inr ⟨a, ?_, b, ?_, e⟩))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this

theorem mem_next (M : ℕ) (S : List ℕ) (t : ℕ) : t ∈ next M S ↔ t ∈ cands M S ∧ t ∉ S := by
  simp [next, mem_nub]

theorem any_congr_mem (l l' : List ℕ) (f f' : ℕ → Bool) (hl : ∀ x, x ∈ l ↔ x ∈ l')
    (hf : ∀ x, f x = f' x) : l.any f = l'.any f' := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).1 hx, by rw [← hf]; exact e⟩
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).2 hx, by rw [hf]; exact e⟩

theorem reach_congr (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S S' : List ℕ),
    (∀ x, x ∈ S ↔ x ∈ S') → reach M good k S = reach M good k S' := by
  intro k
  induction k with
  | zero =>
    intro S S' h
    simp only [reach]
    exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
  | succ k ih =>
    intro S S' h
    simp only [reach]
    congr 1
    · exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
    · apply any_congr_mem
      · intro x
        rw [mem_next, mem_next]
        exact ⟨fun ⟨a, b⟩ => ⟨cands_mono M S S' (fun y => (h y).1) x a, by rwa [← h]⟩,
          fun ⟨a, b⟩ => ⟨cands_mono M S' S (fun y => (h y).2) x a, by rwa [h]⟩⟩
      · intro t
        exact ih _ _ (by intro x; simp [h])

theorem reach_of_zero (M : ℕ) (good : ℕ → Bool) (S : List ℕ) (h : reach M good 0 S = true) :
    ∀ k, reach M good k S = true := by
  intro k
  cases k with
  | zero => exact h
  | succ k => simp only [reach] at h ⊢; simp [h]

theorem reach_succ (M : ℕ) (good : ℕ → Bool) (k : ℕ) (S : List ℕ) :
    reach M good (k + 1) S
      = ((0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])) := rfl

theorem reach_mono (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S : List ℕ),
    reach M good k S = true → reach M good (k + 1) S = true := by
  intro k
  induction k with
  | zero => intro S h; exact reach_of_zero M good S h 1
  | succ k ih =>
    intro S h
    rw [reach_succ M good k S] at h
    rw [reach_succ M good (k + 1) S]
    simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, ih _ e⟩

theorem getD_mem_zero (S : List ℕ) (o : ℕ) : S.getD o 0 ∈ (0 :: S) := by
  rw [List.getD_eq_getElem?_getD]
  cases hs : S[o]? with
  | none => simp
  | some v => exact List.mem_cons_of_mem _ (List.mem_of_getElem? hs)

theorem mem_cands_not (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) :
    M ^^^ a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))))

theorem mem_cands_copy (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) : a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ha))))

theorem mem_cands_and (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a &&& b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩))))

theorem mem_cands_or (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a ||| b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩)))

theorem gt_mem (M : ℕ) (S : List ℕ) (g : Gate) (hg : GOk g) :
    gt M g.op (g.inputs.map fun i => S.getD i 0) ∈ cands M S := by
  obtain ⟨hop, hl⟩ := hg
  have hm : ∀ i, S.getD i 0 ∈ (0 :: S) := getD_mem_zero S
  generalize g.inputs = ins at hl ⊢
  match ins, hl with
  | [], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp [gt, cands]
  | [i], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_not M S _ (hm i)
  | [i, j], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_and M S _ _ (hm i) (hm j)
    · exact mem_cands_or M S _ _ (hm i) (hm j)
    · exact mem_cands_not M S _ (hm i)

theorem reach_sound (M : ℕ) (good : ℕ → Bool) : ∀ (gs : List Gate) (k : ℕ) (S : List ℕ)
    (o : ℕ), gs.length ≤ k → (∀ g ∈ gs, GOk g) → good ((tabs M S gs).getD o 0) = true →
    reach M good k S = true := by
  intro gs
  induction gs with
  | nil =>
    intro k S o _ _ hgood
    apply reach_of_zero
    simp only [reach, List.any_eq_true]
    exact ⟨_, getD_mem_zero S o, hgood⟩
  | cons g gs ih =>
    intro k S o hk hok hgood
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hg := hok g (by simp)
    set t := gt M g.op (g.inputs.map fun i => S.getD i 0) with ht
    have h1 : reach M good k' (S ++ [t]) = true :=
      ih k' (S ++ [t]) o (by simpa using hk) (fun g' hg' => hok g' (by simp [hg'])) hgood
    by_cases hin : t ∈ S
    · have e : reach M good k' (S ++ [t]) = reach M good k' S :=
        reach_congr M good k' _ _ (by intro x; simp only [List.mem_append, List.mem_singleton]
                                      constructor
                                      · rintro (h | rfl) <;> assumption
                                      · exact Or.inl)
      exact reach_mono M good k' S (e ▸ h1)
    · simp only [reach, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨t, (mem_next M S t).2 ⟨gt_mem M S g hg, hin⟩, h1⟩

theorem mod_eq_of_testBit (B t tgt : ℕ) (htgt : tgt < 2 ^ B)
    (h : ∀ p, p < B → t.testBit p = tgt.testBit p) : t % 2 ^ B = tgt := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < B
  · simp [hi, h i hi]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le htgt (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem lower_of_search (n B : ℕ) (f : (Fin n → Bool) → Bool) (T0 : List ℕ) (tgt k : ℕ)
    (htgt : tgt < 2 ^ B)
    (hpt : ∀ p, p < B → ∃ x : Fin n → Bool, List.ofFn x = T0.map (fun t => t.testBit p) ∧
      f x = tgt.testBit p)
    (hsearch : reach (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) k T0 = false) :
    ¬ HasCircuitSize n f k := by
  rintro ⟨C, hC, hsize, hev⟩
  have hok : ∀ g ∈ C.gates, GOk g := by
    intro g hg
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simpa [Set.mem_insert_iff] using h1
  have hgood : (fun t => t % 2 ^ B == tgt) ((tabs (2 ^ B - 1) T0 C.gates).getD C.output 0)
      = true := by
    simp only [beq_iff_eq]
    apply mod_eq_of_testBit B _ tgt htgt
    intro p hp
    obtain ⟨x, hx, hfx⟩ := hpt p hp
    have hM : (2 ^ B - 1).testBit p = true := by
      rw [Nat.testBit_two_pow_sub_one]; simpa using hp
    have := hev x
    rw [hfx] at this
    rw [← this, Circuit.eval, Circuit.wires, hx, wires_tabs _ p hM _ _ hok,
      getD_map_testBit]
  have := reach_sound (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) C.gates k T0 C.output hsize hok hgood
  rw [hsearch] at this
  exact absurd this (by decide)

end PEqualNP.Outside.V_meta_94087__k9_aux.TableSearch

namespace PEqualNP.Outside.V_meta_94087__k9_aux.BaseCert
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (5975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 5 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
0x10fb0fa0f90f80f70f60f50f40000f30f20f10f00ef0ee0ed0ec0000eb0ea0e90e80e70e60e50e40000e30000e20e10e00df0de0dd0000dc0000db0000da0d90d80d70000d60000d50d40d30d20000d10000d00000cf0ce0cd0cc0cb0ca0000c90000c80c70000000c60000000c50000c40c30c20c10c00bf0000be0bd0bc0bb0ba0b90b80b70000b60000b50b40b30b20b10b00000af0ae0ad0ac0ab0aa0a90a80000a70000a60a50a40a30a20a10000a009f09e09d09c09b09a09909809709609509409309209109000008f08e08d08c08b08a00008908808708608508400008308208108007f07e00007d00007c07b07a07900000007807707607500000007400007300007200000007100007006f06e06d00006c06b06a06906806700000000000000006600000006500006406306206100006005f05e05d05c05b00000005a05905805705600005505405305205105000004f04e04d04c04b04a00004904804704604504400004304204104003f03e00003d03c03b03a00003903803703600000003503400000003303203103000000002f00000000002e00002d00000002c00000002b00002a00002902800002700000000000000002602502400002302202102000000001f00000000001e01d01c01b00000000001a01900001801701601501401301201101000f00e00d00c00b00a009008007006005004003002001,
0x10001cc1cb1ca1c90000000001c80000000000001c70001c61c51c41c30000000000000000000001c20001c11c01bf1be0000000000000000000001bd0001bc1bb1ba1b90000000000000000000000001b81b70001b60001b50000000000000000001b40001b31b21b11b00000000000000000000001af1ae1ad1ac1ab1aa1a91a80001a70000000001a60001a51a41a31a20000000000000000000000001a11a019f19e19d19c19b19a19919819700019600019519400019319219100000019000000018f00018e18d18c18b18a18900000000018800018700018618518418300018218118017f17e00000017d17c17b17a17917817717617500017417317217117016f16e16d16c16b00016a16916816716600016516400016300000000016216116015f15e15d15c15b00000000015a15915815715600000000000000000015515415315200000015115000000000014f14e14d14c00000000014b00014a00014914814714614514400000000000000014314214100000000000000000014000013f13e13d13c13b00000013a00013913813713613513413313213113000012f00012e12d12c12b00012a00000000012912812712612512412312212112000011f00011e11d11c11b00011a11911800011711611511411311211111010f10e00010d10c10b10a1091081071061051040001031021011000ff0fe0fd0fc000,
0x128500028400000000000028328228100028000000027f00027e27d00027c00027b27a27900027800000000000027700000000027627527427327227127026f00026e26d26c26b26a26926826700026626526426300000000000000026226126025f25e25d25c00000025b25a25925800025700000000025625525425300025200025125024f24e24d24c24b24a24924800024700024624524424300024224124000000023f00023e23d23c00023b00000023a23923823700000000023623523423300000000023200023100000000000023000022f00000022e00000022d22c00000000000000000000022b00000000022a22922822722622500022422322200022100000022021f00021e00000000021d21c21b21a00000000021921800000021700000021621500021400021300021221121020f20e20d00020c20b20a2090000000000002080000000002070000002062052040000000002030000000002020000000000002010000000000002001ff1fe1fd0000000000000000000001fc1fb0000001fa1f91f80000000001f70000000001f61f50001f40001f30001f20000001f11f01ef1ee1ed1ec1eb1ea1e90000001e81e71e61e51e41e31e20000000000000000001e11e01df1de1dd1dc1db0000000001da0000001d91d81d71d61d51d40000000000000000001d30001d21d11d01cf1ce1cd000000000000000,
0x100033e33d00033c00000000000000000000000000033b00000000000000000000000000000000000000033a00033900000000000000000000000000033833733633533400000000033333233133000032f32e00032d00000000000000000000000000032c32b32a32932832700000032632532432300032232100032000000000000000000031f00000031e31d00031c00031b00000031a31931800000031731631531400031300000031231131030f00030e30d30c30b30a0003093083073060003053043033023010003002ff2fe0000002fd2fc2fb0000000000000000000000002fa2f92f82f70000002f62f52f42f30002f22f12f02ef0000002ee0000000000002ed2ec0002eb0000000000000000000002ea2e92e82e70002e60000000000000002e52e40002e30002e22e12e02df2de0000002dd2dc0000000000000000000000002db2da2d92d80000002d70000002d60002d52d42d32d20000000002d10002d00002cf2ce0002cd0000000002cc0000000002cb2ca2c92c82c72c62c52c42c32c20002c12c00002bf0000002be2bd2bc2bb0002ba2b92b82b70002b62b52b42b32b20002b12b02af2ae0002ad2ac2ab2aa2a90002a82a72a62a52a42a32a22a10002a029f29e29d29c29b29a29900029829729629529400029300000029229129028f28e28d28c00000028b28a000289288000000000000287286,
0x10003f30000003f23f13f03ef0000000003ee3ed3ec0000003eb0000000003ea3e90000000003e83e70003e63e53e40003e33e20000000000000000003e10000003e03df0003de3dd3dc3db3da0003d93d80003d73d63d53d43d33d23d13d00000003cf3ce0003cd3cc3cb3ca3c93c83c73c63c53c43c33c23c10003c03bf3be3bd3bc3bb3ba3b90003b83b73b63b53b43b33b23b13b03af3ae0000003ad3ac3ab0003aa0003a93a83a70000003a63a50000000000000003a43a33a23a13a000000039f00039e39d39c39b39a00039939839739600000039500000000000000039439339200000000039139038f00000038e00000000038d38c00000000038b00000038a38900000000000000038800000000000000000000038738600000038538438300000038238138037f37e37d00037c37b37a00037900037837700000000037637537437337237100037036f36e36d36c36b36a36900000036836736636536436336200036136000035f35e35d00000000035c35b00035a35935835735635500000035435300000000035235135000034f00000000000000000000000034e34d34c00034b00000000000000000000000034a34900034800000000000000000000000000034734634500000000000000000000000000000034434300034200000000000000000000000000034134000033f000000000000000000000000,
0x15010000000005004ff4fe0000004fd0000000004fc4fb4fa4f90004f84f74f64f54f44f34f24f10004f04ef4ee4ed4ec4eb4ea4e90000004e84e74e64e54e44e34e20004e14e04df4de4dd4dc0004db0004da0004d94d84d74d64d50000004d44d34d24d14d04cf4ce0000004cd4cc4cb4ca4c94c84c70000004c64c54c44c34c24c10004c00000000004bf4be4bd0004bc0000004bb4ba4b94b84b74b64b54b40004b34b24b14b04af4ae4ad0000004ac4ab4aa4a94a84a74a64a54a44a34a24a14a049f49e49d00000049c49b49a49949849749649500049449349249149048f48e48d00048c48b48a48948848748648500048448348248148047f47e47d00047c47b47a47947847747647500000047447347247147046f46e00046d46c46b46a46946846746600046500046446346246146000000045f45e45d45c00045b45a00000045945845745600045545400000045345245145044f44e44d44c00000000044b44a00000044900000044844744644544444344244100044043f43e43d43c43b43a00000043943843743600043543443343243143042f42e42d42c42b42a00042942842742642542442342200042142041f41e41d41c41b41a41941841741641541441341241141000040f40e40d00000040c40b00040a4094084074064054044034020000004014003ff3fe3fd3fc0003fb3fa3f93f83f73f63f53f4,
0x159659559459359259159058f00000000000000058e58d58c58b58a58958858758658558458358258158057f57e57d57c57b00057a57957857757657557457357257157056f56e56d56c56b00000056a56956856700000056656556456356256156055f55e55d00000055c55b55a55955855755655555400000000000000000000000055300000000000000000000055200000000000000000000000055100000000000000000055000000000000000000000000054f00000000000000000000054e00000000000000000000054d00000000000000000000054c00000000000000000000000054b00000000000000000054a00000000000000000000054900000000000000000000054854754654554400000000054300000000000000000000000054200000000000000000000054154000000000000053f53e53d53c53b00053a00000053953853700000000053600000053553453300000000053200000053153052f00000052e00000052d00000000052c52b00052a00000052952852700000052600000052500000000052452352200000052100000000052051f51e00000051d00000000051c51b00051a00000051951800000000051700000051600000000051551400051300000051251151000000050f00000050e00000000050d50c00050b50a000509508507000000506000000505000000000504503502000000,
0x100000000061e61d00000000000000000000061c00000000061b00000000000000000000061a00000000000000000000061900000000000000000000061800061761661561400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061300000000000000000000000000000000000000061261161000000000000000000000000000000000060f00000000000000000000000000060e00000000000000000000000000000000060d00000000000000000000000060c00000000000000000000000060b00000060a0006096080006076060000006056046036026016005ff5fe5fd5fc0005fb5fa5f90005f85f75f65f50000005f45f35f25f15f05ef5ee5ed5ec5eb5ea5e95e80005e75e65e55e45e30005e25e10005e05df5de5dd5dc0000000000000000000000000005db5da5d95d85d75d65d55d40005d35d25d15d05cf5ce5cd0005cc0005cb0000000000000000000005ca5c95c80005c75c60005c50000000000000000000000000005c45c35c25c15c05bf5be5bd5bc5bb5ba5b95b85b75b65b55b45b30000000000000000000000000000000000000000000000000005b25b15b05af5ae5ad5ac5ab5aa5a95a85a75a65a55a45a35a25a15a059f59e00000000000000000059d59c59b59a599598597,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063863763663563400000000000000000000000063363263100000000000063000000000000000000000000000000000000000000000000000000000062f62e62d62c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062862762662500000000000000000000000062462300000000000000000000000000000000000000000000000000062262162000000000000000000000000000000061f000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 12 c_Kw

def c_P_0 : List Nat := [
0x12235c52215c472f30e36263a22d58222b58022957e22757c4a653f4a854122f56b9b75690df5094ad5477aa53a7a35433d43730065558de56d7a754544043107255f7a554440a3c803c55b91456e94a56f7a95464764a30a85657ad54079d53c79b53b7a153e79f53d0009810dc63b00922118f21f5f45ef5050e00040db4fb2255c82235c672f30f36463922d58222b58022957e22757c4a653f4aa54222f56b9b75690df5094ad5477aa53a7a35433d43730065558de56d7a754544043107255f7a554440a3c803c55b91456e94a56f7a95464764a30a85657ad54079d53c79b53b7a153e79f53d0009810dc36263a0092231982215f521f5f45f050a0e00040db4fb2255c972f31036663822d58222b58022957e22757c4a653f22f56b9b75690df5094ad5477aa53a7a35433d43730065558de56d7a754544043107255f7a554440a3c803c55b91456e94a56f7a95464764a30a85657ad54079d53c79b53b7a153e79f53d0009810dc3623646390092251992235f62215f521f5f45f050a0e00040db4fb72f31136800e22d58237158322b58036f58122957e36d57f22757c36b57d4a653f22f56b37356c9b75690df5094ad5477aa53a7a35433d43730065558de56d7a754544043107255f7a554440a3c803c55b91456e94a56f7a95464764a30a85657ad54079d53c79b53b7a153e79f53d0009810dc362364366638,
0x114d58a14b5871495856571e800755814f5590008de3ea3cf00428b65a00a29120b28f20a28d20928b2080002926746590040dd4fc0e15f75eb1800db4fb0df6424a664500036872e2256580040dd4fc0e15f65eb17f0db4fb0df6424a664500036672e2236570040dd4fc0e15f55eb17e0db4fb0df6424a664500036472e2216560040dd4fc0e15f45eb17d0db4fb0df6424a664500036272e21f6555537aa6410004c56545527aa6410004c36535517aa6410004c16525507aa6410004be65154f7aa6410004bd65054e7aa6410004ba64f54d7aa6410004b864e54c7aa6410004b664d54b7aa6410004b564c54a7aa6410004b264b5497aa6410004b164a5487aa6410004ae6495477aa6410004ad6485427aa6410004aa6475417aa6410004a864653f7aa6410004a664556c9b764000037364456b9b764000022f64356a9b76400000df6425549b76400007aa64157098163c0009b764056898163c00033b63f56798163c0001f763e56698163c0000a963d0092251c72231a622119721f1966015275f55105f15070dc63b22f56b9b75690df5094bd54f4b15494ad5477aa53a7a35433d43737a554422757c00655540a3c87a754522957e8de56d03c55b4404317a954622b58091456e07255f4764a322d58294a56f0a856579f53d7a153e79b53b79d53c7ad54000098163c5015ec1870e000421e0090db4fb2255c7,
0x10001be03f2fa2fc2fe2f62f807566700c2ff5b02fd5af2fb5ae2f95ad2f75ac1bc5dc30356494b56e00091422836c3361f23006660081eb1181e910d1f115f1ef15d1ed15c5b94995b74915cd4de1f763e0003e74884724741f41f20a76655fa22c5de98163c0000e137066435736e5f94581e574d35822a0093705de22d1e760853921f1875ed50122118f5ef50522f64398163c4aa6474a86464c56540002282222242260e148e6630040dd5070db52a5f019d6031ce0e16020df6424ad6484be65100003f41c40b22966200618508e18304018103f56740c5483ab03800103f3fc17f07917d07856066018755d03b40e6aa65c2cb55e91555b03d40f0003ed42240540e4203e741d66100617d08317f05b56440a5523d703e00118507c0393f518307b18107a18755d91555b00003c03a40e4203e741d56066058414600528a00a14d03214b03129120528f20452b39766f39814901900936c51736814f55929355a8df55500736b00000528c3d23e665f5c233600d1f45dd98163c33b63f00022a94a36e32c32e33033233433865e0081f15f21ef5f11ed5f01eb5ef1e95ee0aa0030a74f51f517c1f317a1f763e0a963d00048e42232c32e3303323340a44585d365d00b2c92462c72452c52442c32432c12420002ca3ed6aa65c3554221e336c5f86085394c565400074c2290e165b3a452f03500800014600500335b,
0x14aa6474ad64800022714900567400a2911eb28f1ea28d1e965635c3ce1815ea4fa0da0040e15015ec1893d036100400000367228b5840dd5370093aa6081e23ec67153003951401451300f00755829355a8df57c4a66450df6424a86464c56540002271476730040e15350db4fa6071da5eb1813eb3a23cf35a51300f52f0350dd5376081e23ec6710df6424c36534a66454c56540002271470036720040db4fe0dd5335ed1886061db3d13663ea3a40080000e15390033a60053a86091e100755867465929355a8df57c51401452f0355300390df6424a86464c36534c56540002271473ec67166a3715da36b5d79b76400000e036236436636836c22d6700040dd5070db4fa5f01965eb17d0df6424ad6484a66450000e021f66f0040dd5330db4fe6061df5ed18c0e16030df6424c36534a864600007543c45722b66e00c2f95a12f75a030356400094a3002fe2fc2fa1b766d00618562518362018161d18755d17d04f17f05000091454e3001bc1b566c00d3392f83372f67104dc4883484531d174652c33b63f4be65100037141c0dd22b32c32e3303323340a560266b5d936e00e22c5de9b764037364498163c00036236436c36a36636837066a5de37133722d1ae5f551073951198163c4b164a0000dd47b66900a28f58928b58729355a0008de00828c29014b6680071bb5eb1b95ea1b75e91b55e81b35e71bd5fd,
0x122d67d0040db52a0dd5176031cc5f81b40e16013e739b3dc38700858d29000a28f58c28d58b28b58a52a03252102614c00514b67b14967729355a14f5591476738df57c0df6424be6514b564c00022767c1815ea4fa3cf35c0da0046571eb0e152d0dd52f2906686021cd6041d30093a13e63973e839e00467a28d58852c03452a0315130118df57c4a66450df6424be6514c165200022714b67b52a0da0046031cc0e16013e739b0080000036790dd6780075588df57c52a0314be6510df64200022714b00467a0040e150a0db4fa5f119a5eb1813d536e3cf35a51301151901c0df6424ad6484a664500022714b0dc0036790000033a60093743ed1e23d519b6095375f150700755867465929355a8df57c51901c53003b4c56544ad64800022714b0040dd6780000033a60093803ed1e23d91a86095375f55100dc0040e16760db67500567453003a51d02000755867465929355a8df57c4c56544b164a0df64200022714967737a0020003d81a70096015f45120075588df57c51d0200056744b164a0002271490e167600000936d00335a3d21903ce1815ee5025ea4fa0075588df57c5130105160190056744aa6474a66450002271490db67500a2911eb28f1ea65635c3ce1815ea4fa0da0040e150528d5860dd5075ee1910093755f019b3d23683d437029355a51301051601951801b28b5858df57c4a66450df642,
0x140d03f3ea56608955a06c00003c42241703817d68f00103b40d03f3e756608c55806900003c42241503818368e00618304017f03e17d03d1855fb5483b000018600940418003f68d00103b40003f3fc0393ab56207f56007a54903f00003c41e41d40518168c67e1bb0e71b30e358041b5964670001be3e61bc43d45306f68b00207147306f4136dc2936c324a00007207443b4542fd68a6882f600c1b766d30356400094a0742fe2f83002fc2fa6890071bb5a71b95a31b559e1b359d1bf5631bd68400094a0741b62f768800618306f1855fb55b3ea03e68618755d17f68003d55c00091400940d41740940542041e17c18068768017e0061830585503cb03800103b68503d55c18755d18568300091440d40940518003e41e17c42068600617f08418308017d07d56540756340000018618018441e42003b68500c3015b12ff5b02fd5af2fb5ae2f95ad2f75ac30356400094a0741bd68400b2c959c2c759b2c559a2c35992c15982cb55e00091403e18568300103b40003f3d00393ab56207f55005754903f00003c40d40541e1816823b903e67f54a04300003c40740541e17d68100103b40703f3c10393ab56408454c04a54903e00003c42040940517f68000103b4000393ab56207d54903d00003c40541e03e17d67f0071b909b1b709a1b50990001be1ba1bc1b258167e67036d5d89b76400000e0362364366368,
0x148a7114df5cd4de1bf56394b57b18755d91557917d05a18105c5533d800047047247448248848f3394451f340f03f0a769d0071b96271b76261b56251b36241bb6971bd6840735621bf56300094a44591443a1853cf3d830007469c0071b30d01b50a11b90e61b70e559145658342659746a07000206f6991bb6971bd6840756672f727e2fb28c2ff26a2fd2692f92676d52816db2906cc26d0735621bf56394b57b00048f3394451f340f03f0a741c45243a43e41644c3cf3d842230169b01214c6911490105313a651235a0020000053a80000083cf00614e6753ec69a30c7164f745947f5d317a6e12a600048f3391f30a730106f4226993037144ef4574775d11706df29e00048d3391f30a730106f42069800206f43a0714155890ba57e09400044507243a3cf3d80741bb69767d3675d53635d30e166422c5de3653303693329b764098163c00073937069667d3695d63655d40e166422c5de37133736733136332f9b764098163c00047b7386950030a54af0a74b10a963d0007035bf0aa47a69400d3355bb3335ba3315b932f5b832d5b71f20081f16921ef62e1ed62d1eb62c1e962b33b63f98163c1f763e00094a3011bb3361f433869300d3356303335b53315b432f5b332d5b233b63f98163c00094a3011bb3361f43381f169200514b03b14703900014e14814c53069168303f5fb00091400918569000103b,
0x118568391557914f5598df55500737f98163c00036a4744883394451f340f03e3d81f00a54595526a50071b50a11b90e61b70e558342659746a0700021b361806f43b30126d6cd26a2fe5db1bb6a31bd6840735621bf5638df55500737f22767c00036a94a44540f9143341843d81f02c817f40943e4520746a44270700026c625a06f43a3006895890ba2ff5ab2fd5aa2fb5a92f95a807356200094a4453d840943e0741bb6a300207144606f42c6ce2736c925e0000724414463d43db0742ff6a20000033a60053a867465929355a8df5550000065310083ec6a169114903a00014e14c5306a000b2c55962c15942cb55e0009142c22c62c818369f00514d03c14b03b14903a1470395313a60020000053a867465929355a14f55900737f3ed08e0095fb8df5713d905f18400618307617f05056741155f3f454f3ca42217a41a15840a1255d24f25ca4d55ba49d0a40030a769d18105c17d05a5533d818755d9155790a963d0000aa47047247447748248748848f3394451f340f03f69e67e1bb1001b362459d4855804211bd5ec07469c30169b45830c7164f75d317a42341156608e3ec69a67465929355a14f55900737f8df5713d905f3ce04118400618304617f07900968d5483b054a3b85603fb40510a43d2b940711444d2e941714e43f2c043b2b04532f941d1615b54896fb4925b749170b4cb5c74ca6fd49a6f9,
0x11ba1b96ab1f128c65f65b3690040000036a93e72396a53f941d1615cd4dd7102f945246b6da28c2fa00c3012556c541f43d2b96fb4903ea2405b61146a84094063b556508354a04317c0063e32313db2291810623d32186a13ed6993dc5553db6913be03a0010393d269722241915441113e40911d2c85db5c94d05c14b75b94982ff26a2fd26970c2ec7042da6fc2c06cc43f44e45c44644543e42607000206f43a2f959f5920d758a0bf5890b75820a107356230356494b57b3355bb03d55c18755d1856839155798df55500737f22767c98163c00036a47247447c4844883394451f340f03e3d81f00a542117e18200807414c1ba2f61b56aa00514b03114902c52b39652738e66e20566a20129000a28f1fb28d1fa66338251e6a828b2071470356723a352e3a214f55929355a0008de14c3da3e23eb3e60036a900514b02514902400014e14c14651e6a80071bb1001b90fe1b50fc1bd0bd1b70b81b30b659d4855894410004451be40f4593ed0756a76a014d03c00014e5306a66a13ed1000095fc1ba0071b90a31b50e41bd0bd1b70b81b30b659d48558242959646d5894410746a45306a04532f97114dd5cc16143f2c041c3f96fd4986a42365b811d2c400b4083bd14d6102c158f54c04a17e00618369f2c92222c72212c32206963d603a0010393d118105c17d05a1bf56394b57b3355bb03d55c18755d2cb55e,
0x114c1b76b200b2c123e2c72216a84056963d203800103b6b02c52262c322503d55c2cb55e00040f91403e42155341c2c86986b158e2c000b17c0062c723718107a6a53f95613f818755d2cb55e18568317f05b18305d2c32252c522600091403e55341c2c869803b6b000a28d58628b58529355a28f1f42911f50008de00865d1496af58628c00a1480052911f528f1f414b01c28b20714703565c36f51836e6723a352e3a20020000056ad3d425e2fe00c3012556c541f43d2b96fb4903ea2405b61146a84094063b556508354a04317c0063db22918107a6993dc5613f803a0010393d269722230356494b57b03d55c18755d18568391557914f55929355a8df55500737f2fd25d0004723391f340f03e3d80a542117e18200814c2f62f82fa0716c941c4102c96ae6a814701f51f38351d37c14f5598df55500737f0003d814c3da0056ad6aa1b40072f76881bf5631bd68494b57b00036a47247447c4844883394451f340f03e3d81f00a542117e18200807414c1ba1b81b21b66ac00617d06c18107a55b3e85613f803a0010393d241714e69722241d1615c74c92c85db5cd4dd70a2e92ff26a7102f944c4566cc43f45246a07000206f42b5960e65900d25890b95850aa07356294b57b3355bb03d55c18755d1856839155798df55500737f22767c98163c00036a4824883394451f340f03e3d81f00a544117e182074,
0x10086ba00103b3cd0393c240d6b855005754f05118000617d6b34076b73006892fb5a91ba6b62ff26a2fd2692f92676cc43f07000206f43a5896b51b76b20735621bf56303d55c18755d18568391557917f05b18305d1bd68494b57b00036a47247447847c4824844883394451f340f03e3d81f00a540b44141f4215530080741b214c6b92ce4424377014a86ca2655bc12d0004783391f30a507130140d6b82b943c41f6fb4906c42555b61140004723391f30a50713014076b76ac1b96ab00036a47247447c4824844883394451f340f03e3d81f00a544142117e1820080741b214c1b61ba6b60071bb0ba1b90b91b50b70001be3d81bc1b21b65896b52f945246b7114dd6da2915cc16141c3f803a0010393c230061c56007a54f05118000617d6b34071145b74906fa2b943c41e07000206f47659b0f358009807356203d55c18755d1856839155791bd68494b57b0004724883391f303e0a540b42145717e1820741b36b400103940403b3b556508354a04300003c03e42140617d6b300b2c52192c323a6923c36a63fe03800103b3dc2c72272c12246986b12c96ae41113e41d1615c14b75cd4dd7042da7102f96c843044644545246a07000206f42b2fb5a22f95a12f75a05960e558a0c05850a907356294b57b03d55c2cb55e91557917f05b18305d00047247c4883391f340f03e3d80a540b44141f421553008074,
0x11f36c75125f51ab0e000422a0090dd5072231984b164a0df64222767c22f6434ad64800044422c0da22821e2242205f16c65120e067d5f51ad3695d63675d53655d43635d34b164a9b764000047a22d6c500922b1a42291a24422cd40c12c7004a75bc4a622d1a522767c22f6430001f33390a55f221e2202242224796c40071bb5a71b95a31b559e1bf56300094a1b61b21bc2f76c31a047749e22c0096ff2c922b19e22319822767c22f6430003390a52285f121e2202244406c21e048d4eb22c00971530322b1de22767c22f6430003390a522860721e2202242224566c100617d08318105156440454e3c200018618417e18242140b0396c000618105c17d05a00018618417e1825526bf0a91b66b558442b58843a0004451be3d84411bc1b206f6be00617d58e18159118755d18568317f05b18305d00091403e5532c16bd00b2c123e2c52192c72212c923c2c323a6a84056923c36963d26a63fe00040f2ca40b41f4213e80396bc00103b3cd0393c255005754f05118000617d6b340d6b84076b703d55c18755d1856839155790004724783391f303e0a540b42117e1820713016bb00a29158d28f58c28d58b28b58a14c6b91b36b40756a73ec6a11bf56394b57b29355a5306a614f5598df55500737f17f05b18305d5526a500036a47247447847c4824844883394451f340f03e3d81f00a540b44141f421457459,
0x10008de00800314828c2903e56d600617d5e21815e41835e517f5e30001861842c22c62c42c003f6d500207542206f41258009857f08f00007207043b43d1b36d400207542206f41258009857f08f1b26d107356200094a3eb3ce1bc45743b43d0706d36840755fd00094a03f1bd6d20071bb0f81b90f61b70f51b50f459b47d07400206f6d00735621bf56300094a3eb3ce45743b43d0701b21bc6d167e1bb09358041b57e4120001be3ce43b43d1b21bc06f6d000a29158d28f58c28d58b28b58a29355a0008de00814d6cf33536e5f94446c622a0092296c95f050a22767c22f6434ad6480000da22c73822222421e2200e16ce0081e916a1eb1301ef1225d04ea5be4ad5ba49d0a46cb1f15b60ab6cc1f55c11f35bb1f763e98163c00047b48f48847748248448b48d1ec3356cd6a13ed1790095fe1f06c81eb15b1e915a5d34f95cf4e95cc4e11f35bb1f55c10075585306a614f5598df57898163c00048f48848b3350ab6cc0081eb1501e914a1ef15d5c94d15c74ca5cd4de0a60031f15b61f35bb1f55c11f763e0a963d98163c0004884824841ec3350a40aa6cb0030a74a90a549d0ab48c5bc1295bb1215b51050a963d0004704774781ed6ca33336c5f840e1a95f45124b164a0007380e12296c90081ef1641ed1631f763e0001e81ea1f41f21f05ce6c800d3355bb3335ba33b63f98163c00032c32e338330336,
0x14fd4a66450005eb0e16eb4fc4a66450005ea72e0dd6ea4fb4a664500072e0db6e94fa4a66450005ea0db6e800d33b63f00033432e32c3323303363386e700922f64322767c00022c22a22222421e2202286e60081f763e0001ec1f21f41ee1f01e81ea6e50040df6420000dc0e00da6e40030a963d0000a60a40aa6e36d62911f928d1f714902066037b51c37a0008de0083d93e50036e200618304018103f17f03e17d03d0001861845496e148d5b410a0aa5bc4042ad98163c0001f34716f93376e000103b3f20393ef41a2ee3366d94056d855f07554903f00003c68c03e4716a270f0a61f31816df0081ef1441eb1181e910d5c54c65b949c5b74950aa0030a56dd1f763e0a963d0001f04714734754810a61ec1f41f26de6db1ef10632f2de32d2dd5b44867084c10001f04714810a61ec1f41f20a56dd0030a54860ab5f05b51050a963d0004713300a61ed6dc0081eb1041e91035b44860a40030ab6da1f763e0a963d0001f04710a61f21f41ee32c32e1ec6db0081eb5ef1e95ee1f763e0001f01f21f41ee32c32e1ec0ab6da4860a40035b51090ab5f30a963d0004710a64043361f36d90010393ab03b3ae00003c68c03e5484056d86c732f5b832d5b71f20081eb62c1e962b1ed62d98163c1f763e00094a1bb1f03303361f41ee3386d758428a00a14600528f20214b02e66c39352839214f55929355a14d6cf,
0x152e4c16520000db60574971a52d4be6510006030e171952c4be6510007460dd60271852b4be6510007460db71752a4be6510006020db7165294bd6500006000e17155284bd6500007450dd7145274bd6500006010dd7135264bd6500007450db6017125254ba64f0005ff0e17115244ba64f0007420dd5fe7105234ba64f0007420db70f5224ba64f0005fe0db70e5214b864e0005fd0e170d5204b864e0007400dd5fc70c51f4b864e0007400db70b51e4b864e0005fc0db70a51d4b664d0005fb0e170951c4b664d0000dd73e5fa70851b4b664d00073e0db70751a4b664d0005fa0db7065194b564c0005f80e17055184b564c00073d0dd7045174b564c0005f90dd7035164b264b0005f70e17025154b264b00073a0dd5f67015144b264b00073a0db7005134b264b0005f60db6ff5124b164a0005f40e16fe5104b164a0005f50dd6fd50f4b164a0000db7395f56fc50e4ae6490005f30e16fb50d4ae6490007360dd5f26fa50c4ae6490007360db6f950b4ae6490005f20db6f850a4ad6480005f00e16f75084ad6480007350dd6f65074ad6480005f10dd6f55064ad6480007350db5f16f45054aa6470005ef0e16f35044aa6470005ee7320dd6f25034aa6470007320db6f15024aa6470005ee0db6f05014a86460005ed0e16ef5004a86460005ec7300dd6ee4ff4a86460007300db6ed4fe4a86460005ec0db6ec,
0x122767c0002fe3341841ba8de36a1f02c87495da9b76400003710e022d7485d99b764000036f22d7475d89b764000036d22d7465d79b764000036b22d7455d69b764000036922d7445d59b764000036722d7435d49b764000036522d7425d39b764000036322d7415d29b764000036d22b7405d19b764000036b22b73f5d09b764000036922b73e5cf9b764000036722b73d5ce9b764000036522b73c5cd9b764000036322b73b5cc9b76400000e022936d73a5cb9b76400003692297395ca9b76400003652297385c398163c0001f50aa3397375c298163c0003371f57365c198163c0003351f57355c098163c0003331f57345bf98163c0003311f57335be98163c00032f1f57325bd98163c00032d1f57315bc98163c0001f33370aa7305bb98163c0003351f372f5ba98163c0003331f372e5b998163c0003311f372d5b898163c00032f1f372c5b798163c00032d1f372b5b698163c0000aa3351f172a5b598163c0003331f17295b498163c0003311f17285b398163c00032f1f17275b298163c00032d1f17265394c56540006080e17255384c565400074d0dd7245374c56540006090dd7235364c56540000db60974d7225354c36530006060e17215344c365300074b0dd7205334c36530006070dd71f5324c365300074b6070db71e5314c16520006040e171d5304c16520007490dd71c52f4c16520006050dd71b,
0x133373432d73132f7323357350001f522b75635148c4f074b7205d11720dc6e44577540e15f90db6e836f3135eb18443b10c5b548d4703150aa7373386e733773633173333373432d73132f73233573537066a36d74036373b36973e36773d36573c36b73f0001f522b72f7556e40db6e80dd71f0e15f95eb1846061df00043a36e45722b7546e40db6e80e15f95eb18422a75236d31236731036330e72e31636f3343706963693323653307386950dd66947a4b35bf13743b10c5b548d0004044711f50ab4447536e622918222518022317f22117e5ea6e822d7480da6e421f66f0e17510004040ab0dc36436837136236636c22a7526e62295f82235f621f5f42255f72215f522d6040000ab36436836236636c22a0e175100617f59018359518159218755d00091418403e17c2c37503bd54c04a03a00117e0060393f01816df41a2ee3366d94056d85496e118755d03d55c00091418403e68c47170f0a61f340817c1826a274f65e3332e03312cb32f2bb32d2b13392b07094c47014aa6fd49a6fb4926f948a00094a43b33422a36e4704724744784800a774e66a37135136d31236330e74b71e72e6e936531736731836931900040436a48d6077310db74d6ce2215f52255f72235f60e06e40db71e21f1d90dd72000022c73874b36436636860774c66322767c00022248e2242280e174b5de98163c00022c37074a5db,
0x18df57118400617f05b5523d740f1aa5f56fd17d08356440a4211dd60771f18305218105154e3c940b19d5f16f518755d91557e1bb7590001f50dd22943b03f3ce43d75b0071b30f31b90aa59a47b5844306df29e6c92601bf5631bd6840756000aa7373386e733773633173333373432d73132f73233573594b57a0001f540a4204414571ba0711b41b630175a33947d4bb73a7015c013f5f71af4464454113df58a0c35540643da38351e6a81470145153613d104854b3b940618a5ec6ee73131c4734955b611643c75807000206f41230000c57f0932ff5ab2fd5aa2fb5a92f95a82f75a707356230356494b57a0756000aa7373386e733773633173333373432d73132f73233573537074a22d6c547b66914f55914d6cf0040000036e23d805e3e407755e3f341b1c86017130095fb0075588df57118400617f05b5523d740f1aa5f56fd17d08356440a4211dd60771f18305218105154e3c940b19d5f16f518755d91557e0001f50dd22943b03f3ce1bb75904754a3b83d109d40725558141e6c541f00003f1851bb30107143c75805c1806855533d403a0010393ab5496e118568303d55c18755d00091440540e41e42003e7574a45bb12747732b44119f7356f65f16f50dc6e40e16eb5ea18543a10b5b448c4713160db6e972f75537066a36d74036b73f36973e36773d36573c36373b0aa7373386e7337736331733,
0x119822b7562251995f06f73706640e075d0aa7373386e733773633173333373432d73132f7323357350001f572e30175e0071b50b71b90aa1b70a91b309858843f58443058141e07000206f42c6cd26c6c926030075c43d75b1bb7593cf04218400617d08317f05b18305218105156440a5523d754e3c95493b103e75744012743a10b18755d5ba4a45b448c4211dd41f1d540f1aa40b19d40418291557e47732b4713164441372286e637074a5be4b322d6c52251c72231a62211975ea6ea47b66960771f60571b6017135f56fd7356f65f16f50dc6e421f66f0735621bf5631bd6840756000aa7373386e733773633173333373432d73132f73233573594b57a22b7560db6e90001f572e0e075d0071b96271b76261b56251b36241bf5631bd6840756000aa7373386e733773633173333373432d73132f73233573594b57a0001f59141851ba30075c0071b96271b362430175a1b70c01b50bf58b44544713f5c14bb47c33973a7015f71af4113df5540643da38351e6a81470145153613d104854b3b940618a5ec6ee73131c4734950706d35b61161bf5631bd68407560094b57a4401275ba4a447732b7356f64561725d04f048d35137074a22d6c547b66974b7200aa7373386e733773633173333373432d73132f7323357353ea08714f55914d6cf0040000036e23d805e3e407755e3f341b1c86017130095fb007558,
0x168d76367d0e166422c74a36330e36530f36731036931100072f37076200c2ff5ab2fb5a92f95a82f75a71ba76030175e2fd68a4551695cf4e948a34c74834a43a10b41e1d436c5f85b448c2286e647131622519922319822118f21f18722d60437066460471d5f06f75ef6f35ed6ef0e075d07356230356494b57a0756000aa7373386e733773633173333373432d73132f73233573522b7560001f572e7610071b90f61b50a81b70b81b30b659b47958542e58943d07075f1bf5631bd68407560094b57a4451385bf4b447a3367386ce0db6e94411285bb4a547632a73432740a19c4571735d14f148c35074a34e4201dc60672136c5f82286e622d60421f1875ed6ef22118f5ef6f322319822b7562251995f06f73706640e075d0aa7373386e733773633173333373432d73132f7323357350001f572e1ba76067e58041b1b36d406e0020735621bf5631bd68407560094b57a43a10b5b448c47131643c1155b649447331d73131a36c5f840718b2286e622d60421f18722118f5ef6f322319822b7562251995f06f75ed6ef3706640e075d0aa7373386e733773633173333373432d73132f7323357350001f572e1ba07075f00207142f06f4136c82616c324d07356294b57a0756004051835eb6eb43a10b5b448c4713164411285bb4a547632a73432740a19c36c5f82286e622d60421f1875ed6ef22118f5ef6f3223,
0x118a6027165fe70e5fa70673a7005f66ff5f26f87326f15ee6f05ec6ec17f07e0da6e45624020dd71c03e76474834d68d76348a4e83cf0945cf16857f41445547006e0020714166c224e07356243b10c5b548d47031537076272e76100755803d55c18755d2cb55e91556d8df5736dd29641f76630000c2ff5ab0756000aa7373386e733773633173333373432d73132f7323357352f75a72fb5a92fd5aa2f95a830356494b57a0001f51bb0e02294057681725d04f045747648d35159b0f774b71e3eb0886061dd56540b0aa7373386e733773633173333373432d73132f73233573537076272e7610001f51bb22906f03f0db18542176700617f04a18308018508217d07d18107f54d3c156340303e76468d7633cf0943e80ef57f41459846f45416806e0025ce4e807141648b34d4081926c224e74971a5ee6f04047520da6e40dd71b6041d507356222b75636330e36530f36731036931143b10c5b548d47031537076272e76130000c2ff5ab0756000aa7373386e733773633173333373432d73132f7323357352f75a72fb5a92fd5aa2f95a830356494b57a18755d2cb55e91556d8df57336d73a0001f51bb0e022941f76600617d08356440a17f68003d55c18755d00091440540903f1801821844207656e15486d818568303d55c18755d00091440568c03e76400b2c92102c720f2c520e2c320d2c120c0002ca3ce,
0x15598df55500735d00091441a41e42042203e3ce0392c218376e1832286e64043122255f736c7512235f62215f521f5f422d6045eb6eb0aa7373386e733773633173333373432d73132f73233573522b75636330e36530f36731036931172e7610001f50e176d6e622518022317f22117e5ea6e80da6e40dd76b22976a22d67d21f66f22b75636330e36530f36731036931172e7610001f51bb0e076c6e62251c72231a62211976017135f56fd5f16f500022a21e22c2280dd76b00618308c18108b17f08a17d08956740c03800118568303f3b054976903b40e6aa65c3cf0943ec0ff57f41559c48307000245817c06f43b5d24f86e12a66cd26c48f3594231e440f1aa74d7246097235f56fd0dc75244475340576836d73a07356222b75636330e36530f36731036931143b10c5b548d47031537076272e76130000c2ff5ab0756000aa7373386e733773633173333373432d73132f7323357352f75a72fb5a92fd5aa2f95a830356494b57a03d55c18755d2cb55e91556d8df5730001f51bb0e022976a6e11850410001863ce5497691fa28c65f6633840040000036a93ea08756440a42176714d6cf3e707c3e30730095fb3db0c33d30a518400658b44458342518306944713f43f11e5613fc55d3ee5593e75c14bb6ce2751816825b949c6c625a17d68141c1ce4181c24141b847c3394101af40c1a1474320408192406,
0x12c32436ab40c03800103b40d03d55c56677318568318755d2cb55e3ce7714231e46097234211dd60771f41f1d560571b41b1c86017134131b55f97030dc6e40db6e80e176d91557e0001f52295ea03e1837750071b90cc1b70b11b50a11b309858f45058743658342658141e1bf5631bd6840756000aa7373386e733773633173333373432d73132f73233573594b57a1bb76c0e176d0001f543c43e44244a07177400618308c18108b17f08a17d08900018618456677300a2911eb28f1ea28d1e928b1e865635c00400000335a29355a0075585137708df5560003cf00814e77276f18108b17d08956740c03800103b40e6aa65c3ec6a100935e5137705306a614f5598df55500735d03d55c2cb55e00091441241a41e42042203e3ce77100514d01214b01114901014700f00014e51377000514d01214b01114901014703551235e52e3a43eb2410086a12c800b3ed65c2c72332c522a6ab40c6a94066a33f169b3e02c158f56608a56408455e07455606517e00618376e2c37502cb55e5306a614f5598df55500735d03800103b68518568318755d03d55c00091441241a41e42042203e3ce18017c76f00514d01214703514903314b02e51235e52e3a452c3a05283940086a13eb2413e52353e923d3ed2462c800b6ab40c6a94066a73ff6a33f12c75972c55962c159456608c56408656208055e0762cb55e5306a614f,
0x118a6a94064153e140d3cb6933c44073b256408455906755105654e05054b04407356230356494b57a07560044475340518347031540b19d5f16f54401275ba4a447732b7356f64541685ce4e848b34d74971c4561725d04f048d35174b72037076272e7610aa7373386e733773633173333373432d73132f73233573500877214f5598df5722c800b2c72452c12422c52442c32436ab40c03800103b40d03d55c56677318568318755d2cb55e3ce7714231e46097234211dd60771f41f1d560571b41b1c86017134131b55f97030dc6e40db6e80e176d91557e0001f52295ea03e17f77600c2f72982fb25c2fd2692ff2943012962f92926de4776c842c6cc43b6dc47006e00207177444b1495c54c648033c73e7085fb1b84153e269d22c3df38a52202944312e43f11e43d11614c0055bd4ac5b949c5b749514703514903314b02e47832d47432047231c52e3a452c3a05283947366fa7326f27306ee3eb2413e923d3e52355f31a15ef1925ed18a6a94066a73ff6a33f140d3cb4093ba4073b256408656208055e07655105854d04c54b04607356230356494b57a0756004447534051834703154401275ba4a447732b7356f64541685ce4e848b34d74971c4561725d04f048d35174b72037076272e7610aa7373386e733773633173333373432d73132f73233573500877214f5598df5722c800b2c72452c12422c5244,
0x160771f4231e46097234401275ba4a447732b7356f64561725d04f048d35174b7200dc6e40db6e80e176d37076272e7610aa7373386e733773633173333373432d73132f7323357350001f52295ea03e77a0071b90cc1b70b11b50a158f45058743658342644b14944312e43f11e5c54c65bd4ac5b949c48033c47832d47432073e7087366fa7326f25fb1b85f31a15ef1924153e140d3cb4093ba55906655105554d0491bf5631bd6840756000aa7373386e733773633173333373432d73132f73233573594b57a37076272e7611bb76c0e176d0001f52290dd0390711b217d77900c2fb6152fd6162f961417c00618161c30175a1b709a1b50992f759d5800983035641bd6840756000aa7373386e733773633173333373432d73132f73233573594b57a1bb76c0e176d18755d0001f591440a4204414571842c918217e0712fe1b37780f31b26be59a4761bf5631bd6840756000aa7373386e733773633173333373432d73132f73233573594b57a0001f54454414573d806f77700c2f72982ff25e2fb25c2fd2693012962f92926de4776c842c6cc43b6dc47006e00207177443f11e5b949c4743207326f25ef1924093bb6912173d336d44b14944312e51601943d1165c54c65bd4ac1480055b749514703548033c47832d14d01d14b01c47231c52e3a473e7087366fa5183747306ee3eb2415fb1b85f31a13d521c5ed,
0x16d227d5bd4ac6ca2655b949c6c625a5b74956c425548033c4141b847832d40c1a147432040819247231c40618a73e7075fa7067366f95f26f87326f15ee6f07306ed5ec6ec0da6e40dd72474c35948e4f85d317c45947f6e12a642341156608e06e0023ec6a10714165306a66c224e14f55900755830075c0095fb8df5710735621bf5631bd68407560094b57a43b10c5b548d47031537076272e7610aa7373386e733773633173333373432d73132f7323357351bb76c0e176d91557e4041825ea77b0001f522903f18577c55914e7728df57100968d3ce7691846e118103f5483b003e77a40518318755d91557e0001f52295ea77b6fa5f31a173732d40d3cc4794ac69521e5bc12e3d737944277451a01e44b14943f11e43d11614a0055c54c65b949c5b749514703548033c47432047231c52e3a473e7087326f27306ee3eb2415fb1b85ef1925ed18a6a94064153e14093ba4073b256408555906854d04b54b04518000617d7791b37782ff24c6c341607000206f77714d02214902051c3803d92236973d35526bf17f77618377500877214f5598df5722c800b2c72452c52442c32432c12426ab40c03800103b40d5667733ce77118568307356294b57a07560043b10c5b548d03d55c18755d2cb55e91557e44475340518347031540b19d5f16f540f1aa5f56fd4131b55f970341b1c860171341f1d560571b4211dd,
0x137445617244413751c02151901c5d04f05be4b314a00548d35114d02947b69514901914701474b71e52338a7396fc51736d5153666061dd3de22c5f41aa3d22173d021442040769c3e540e3d46903bf68e3b756408555906855205c54d04b54b04500877214f5598df5722c800b2c720f2c120c2c520e2c320d3ce76368c7642cb55e40618a5ec6ec4081925ee6f04141b85fa70606e00207177444312e5bd4ac47832d7366f943d1165b749547231c7306ed44b1495c54c648033c73e70743f11e5b949c4743207326f10da6e40dd7236081e442240d03a0010393ab5496e14041825ea77b03d55c56677318568303f78018755d91557e0e176d37076272e76107356294b57a0756000aa7373386e733773633173333373432d73132f7323357350001f522918178177f18577c0393ab5493b10e176d4041825ea77b0001f522903f78066241d3fc40a3c956007a54f05118077e00022903f0e003818477f00617d08317f05b18305256440a5523d754e3c94211dd40f1aa40b19d60771f5f56fd5f16f50dc6e40db77d18755d91557e0000e022903f03818418077e00617f04a17d68f18368e54d3c14161bd4141b84081925fc70a5fa7065ee6f003d55c42341156677318755d91557e00022903f0381841800db77d0071b90cc1b70b11b50a11b309858f44f58743558342558141d44b14944312e43f11e43d1165c54c6,
0x125d2fb25c58442b6c842c1bf5633035641bd6841bb76c40618a5ec6ec2ff2a46e047f06e00207177444312e5bd4ac47832d7366f943d1165b749547231c7306ed44b1495c54c648033c73e70743f11e5b949c4743207326f107356294b57a07560045817c5d24f848f35974d7220da6e40dd7230e176d6081e442240d03a0010393ab5496e103d55c56677318568318755d37076272e7610aa7373386e733773633173333373432d73132f7323357353ed3aa0087723ce7635306a614f5598df5722c800b2c720f2c120c2c520e2c320d68c76403f7804041825ea77b2cb55e91557e1817810001f522944178325a30000c6c74252f959f5820a13035644081925ee6f02ff2a46e047f45817c5d24f848f35974d7223ed3aa0087723ce7635306a614f5598df5722c800b2c720f2c120c2c520e2c320d68c7642cb55e2fb25c2fd25d6c842c2f76881b70a958442b06e00207177444312e5bd4ac47832d7366f943d1165b749547231c7306ed44b1495c54c648033c73e70743f11e5b949c4743207326f10da6e40dd7236081e442240d03a0010393ab5496e14041825ea77b03d55c56677318568303f78018755d91557e0e176d37076272e7610735620756000aa7373386e733773633173333373432d73132f73233573594b57a0001f52294411b578232b7356f44764a45f019d5bb12740a3c644177769221c3d93813d4,
0x114978a14d6cf00755814f55929355a0008de3d13d400878c3630040006591f000335f29066828d5885150160075580008de3d100814b78b00000537000335f51801b5150150000063d13d400814978a0071b90a31b70a25824286c77882fb2516c442058167e1bf56330356400094a43d43f3d24081bc0711b21b42f62f82fc1ba78900c3012592ff2570003023d24082f62f82fc2fa6c77880a41ba67e58242358041b06e0021b36d41bf5631bd68494b55f00007243b43d43f3d207407078700c2ff26b30126d2f72660003023d940f2f82fa2fc6cc7866e622518022317f22117e5ea6e80da6e40dd76b22978422d67d21f66f0e176d36931136731036530f36330e72e76122b7560001f57856a814701451f3865153663da2283d02146983dd68e3b714d01d55506354b0465183741820063d521c17f05017d04f6933c654f3c540b19d5f16f473432b4764a45bb1274417831817814101af40618a5f66ff5ec6ec0da6e40dd7230087726081e414f55942240d8df57203a0012c800b0393ab3ce7632c720f2c520e2c320d2c120c5667735496e168c76418568303f7804041825ea77b2cb55e18755d03d55c91557e0aa7373386e733773633173333373432d73132f73233573537076272e7610e176d0001f522978461417c0062f800c17f61818361f3012556c541d5800981b20071b57822f76881b90aa1b70a92fd,
0x107343107142f0004403d56c943d1b20747986e51ef1101ed10f1e911f1eb1201f57850005ba1f21f05b779715c5cd4e21ec6de48834848033c47432047231c47031574671773e7077326f17306ed72e6e90da6e40dd6f673432b4764a41f57850005ba3710e01f20a61f00ab7966db32f2a932d2a81ef1061ed1056f84875b44861f57850000a60a51f21f04717956e51f11651f317b1ef1771ed1765cf4e65d34f51e911f1eb1201f57850005ba4233e948a48e0a77944a20a66e36ff2c90a549d3385dd4761a00ab60436f74722c6e622118f21f1875ef6f35ed6ef2251992231980e07915f079094b55f0734311f57850002284405ba22a7932556c541d30000c06e0022ff5ab07141e0755fc58009d2fb5a930356494b55f0000724073d10092f62f82fc43c1bb79267d22c6e636931136731036530f36330e22117e72e6e95ea6e80da6e421f66f2231982251990dd6f55f079000022822a0e079167d22c6e636931136731036530f36330e22518022317f72e6e95ea6e80da6e40dd78f0e16f722119721f19600022822a5f07906c522c76b47b66900022822a21e0dd78f0071b96221b76211b56201b361f30124e1bd5af1bb5aa6c324a1bf56391556d8df57200094a2c91834052fd78e7882fb2560003023d24082fc2f82f66c778d00a2911f028f1ef28d1ee65836000200000537028b58451801a14600514b78b,
0x136573c36b73f1b37a41f57850005ba0e01f222b0755851bc43c7a566e45647c43d42259b0f358009800022b0751b37a46e30ab7960a548e0a74e65b77975ce6c81e911f1eb12047231c7306ed48b34d74971a0da6e40dd71b1f57850005ba3710e06051f21f07a367e1bb09c0001be1b21bc3d05817a26d043c18c43a1845ec6ec5ea6e80001be22b1b21bc06f3ce0db7a16c81f31671e911f1eb1201f57850005ba1f041f5ce7a06e733773032d72b3392b83352b53332b43312b332f2b21f27976fa48f5b648e0005ba1f03d043c4730aa0a579f0071b90ee1b70ed1bb0ac1b50a81b30a759947258542e1bf56394b55f0734310004403d54541bc07179e0981b20071bb09d1bd09f1b50ec1b90aa1b70a95814225984745844321bf56394b55f0734310004404073d143d45407579d0071b50ec1b90aa1b70a95984745844321bf56394b55f0734310004404541b21bc1ba07579c00a2911f028f1ef28d1ee00029228a65979b00514903314b02e14703552c39c52839252e3a20020000056ad14d6cf00935e3ea2403e823c3e42343db2293d92233cf2116a823f6a623b6a223369922769722168d20f00755851377014f5598df5720002c92c779a0961bc0071bb5fc0087723ce76368c76414f5592cb55e91556d0001be8de03e1b20751b81b41b657e4057990ac1ba67e58542d58041b06e0021bd6841bf56394b55f,
0x118441c41441641803b7aa58414600528a00a1496af2911f528f1f414b01c65c36f51836e14f55929355a14d6cf0000080038de28c3d57a958428a00a14600528d2061496af2911f528f1f414b01c67039d65c36f51836e0020000057a73e80ef5984744551d76057a314d6cf1f112429355a14f5590075583e70e83d30a50095fc3d40ab8df5731ba0071b50a159746e58342a4521d043e1936027165ee6f00da6e40dd7a658142243c7a51bf56394b58037066a36d74036373b36973e36773d36573c36b73f1b37a41b70a91b90aa5844320005ba0e01f222b4400751bc7a81f128c65f65b3690003d23e60057a76e51ed62d1ef13a3392d95c04b57044b647c33973a7015f71b144744858a0c33da38351e6a80a46e31470140a74e65153615ce6c800400014d6cf1f112414f5590075580036e23d109d0095fc3d40ab8df5733e40e03d86b51ba79c5944655884400ab4a448b34d4551d74511ca4451ac47732b74971c60571b6017135f56fd7356f61e911f1eb1201bf56394b58037066a36d74036373b36973e36773d36573c36b73f1b37a41b70a95844321f57850005ba1f222b4400751bc5800dd7a66e30a548e0a74e60ab4a45b77975ce6c847231c48b34d47732b1f11247306ee74971c7356f63d40ab0dc6e41ba67e0db6ec5804215ed18c1e911f1eb1201bf56394b58037066a36d74036373b36973e36773d,
0x15ee6f072e6e90da6e40dd71b37066a6041d70e160336d74036b73f36973e36773d36573c36373b4053ab5496e118568303f6d218755d4544745990f107468494b56e9155750001bd44054d03941e2c93d522b7b36e30ab5f20a74e73352c60a54967122fc6ff2c95b911a33863794b56e9155751f57850001bd4404553d547548a3d21f17b26341ea6c83392fc1e91627134e75cf4e60a66de1ed1215ba7a347031572e6e947231c7306ed4743207326f148033c73e70748b34d74971a0da6e40dd71b0e160307468494b56e9155756041d737066a36d74036373b36973e36773d36573c36b73f1f57850001bd45522b1f21f07b100103b3f80393c256007b54f05203d55c03f6d294b56e91557500040b1bd41c1837b03cd03a0015500570396c018000603d55c18755d18568303f6d294b56e91557500040b1bd42117c40c17e1827af3484894dc7467187112f86031d037066a36d74036373b36973e36773d36573c36b73f00022b3390a50dd4527ae6e51ef6361ed6351e911f1eb12094b56e9155751f57850005ba1f21bd1f03387ad1115b648e1f079f0000aa43c3d05ba4730a57ac58e17c0062c000b17f07e2c323a1830521810512c921b2c721a2c52195623fd6a63fe54e3c26923c318755d2cb55e18568300091403e40b3d441f0397ab00618107a17f07117d06c1830695613f855d3ec55b3e85593e3000186,
0x168494b56e9155750001bd22a4400397bc6e30a774e0a56c23356cd3385dd4891d24761a048c1e048a1d84851c64831c14811bc4791a547519547318e4711860ab60447a6c536f7471ed12122c6e648e74b5ba7935eb6eb5f36fb5fb7095fd70d5ff71160371960471d60672121f1875ed6ef22118f5ef6f32231982251995f06f71f578500094a22a44043b0e12287bb5dd3397b936f74722c6e62291a922519922319822118f21f1875f46fe5f06f75ef6f35ed6ef0e07b843c42158109e41d3f540f3d14073b256107955305b54b04440a0ad58443207468494b56e9155751f57850001bd22a44003917f7ba7b76fa2b93657420ab60422c6e62291a95f46fe21f1875ed6ef2251992231985f06f722118f5ef6f300022a44040e43d0e13397b96f55f019d0dc7b522879100022a40b41c0e07b849247318e0a66e322c6e60a56c22291a922519922319821f1872215f55f46fe5f06f75ed6ef00022a44040e3396fb0aa3640e17b767d3697443677433657423637410e166422c74a0003707b67166031ce0da6e422879100041c22a0dc0e07b542a5820a643e2bf40811c6fc4975b849607468494b56e9155750001bd1f33394750a57b42fc7134e73386c70a66e33377300ab4e80a54865cf1665b510933172d32f72c32d72b1f27b11f17b23d32186913bc4090a658342a48b34d47432043e19347031574971a7326f1,
0x141a3ce7633385dd58009f57e09668c76447732b36f34747231c40618a4703154041827356f47467177306ed5ec6ec72e6e95ea6e80da6e40dd6f55f019d2287910e17bf45346e5960ea41c7be45948559c10242240d03a0010397bc40a0ad58443203d55c2cb55e07468456677318568303f6d294b56e18755d9155751f57853707b60001bd22a3d514e4407c17971f11241f31265b64935bb4a00003d540b4734766fa0a77c06e51eb1181f310a1e910d1f11085b94995b54895b74913ce7630a66e368c7640a56c24040953385dd57e41947519547318e4711860ab60436f7471ef1221ed12143b7bb22c6e65ba7932291cf22519922319822118f21f1876037195f06f75ef6f35ed6ef5eb6eb2cb55e07468403f6d294b56e91557541c7be1f57850001bd22a4400e17bf6e30a74df0a56c27102f93385dd4891d20ab60436f74722c6e62297bd22519922319822118f21f1876037195ff7115fd70d5fb7095f06f75ef6f35ed6ef45246d0e07b85970e940a0ad58443207468403a0010397bc03d55c03f6d294b56e9155751f57850001bd22a44041c7be7aa4191c34151b94171be18755d18568303f6d294b56e9155750001bd03b41c5fa5fc5fe2297bd1dc2287bb6067210e07b841d3f55610784216c017c00617f7ba43a41918305218105157f09554e3c24053ab5496e118568303f6d218755d40a0ad584432074,
0x110242240c6aa65c3ec6a15b510700935e3cf7c55ba1242cb55e5667730075585306a65137706fe2ca0ab7c23372ad6f82b043a41957f0954053ab03800103b3c640b0ae5854334407c169221c03d55c5496e118568303f6d218755d07468494b56e91557514f5598df5723707b60001bd22a3d52c93391f17c86e85eb1820da6e42287910e17c636d3260dd6f636932536732473432b47048a4764a03707b600022a40a4046f95bb0a77c76e622d1862215f521f5f42295f82255f72235f65eb6eb36330e36530f72e3163707b600022a47136636836c0e17c66e622d1862215f521f5f42295f82255f72235f65eb6eb0e07b536530f36330e36d3260dd6f636932536732472e31673432b4704894764a00a66e30a57c441d3f66a52383e739b52a7c35d31785193753ed3aa5b41080087725306a614f5598df5725ba1243707b600022a3d52c940a0396ff0aa1f13cf7c574b2255f72235f622965b0e07b50dd6f636932536732474d35873432b48f4f247649f3707b600022a6ff5bb5d241c0a57c400514d03214b03114701a14901b00014e51852a7c37723ce2ac0095fe3345f21f06da1ef5f11ed5f01f35f332d2a832f2a93312aa3332ab1f578500014e6f93360ab7c26da1ef5f11f35f31f15fe1ed6dc0aa6e30a77c00a54873333083313073372c832f2c232d2c16fb2b80087726f92af71730c6ff2c943d42243b,
0x17cd43a41957f0954053ab03800103b3c640b0ae5854334407c114f55969221c8df57203d55c0746845496e118568303f6d294b56e18755d9155753707b61f57850001bd22a3d52c97ce6ea5eb1820dc6e42287900e16f75f17ca21f65536332222165673532a0db6f136531e47749d72f3157333205bb1254716d94757b41f27cb0a46e30a77cc1f17c80ab7c23372ad6fe2ca6f82b043a41957f0954053ab03800103b3c640b0ae5854334407c114f5598df57269221c03d55c5496e118568303f6d218755d07468494b56e9155753707b60001bd22a3d52c93397cd6e85eb1820da6e42287910e17c636d3260dd6f636932536732473432b47048a4764a13707b600022a40a4046f96ff0a77cc6ea5eb1820dc6e42287900e16f75f17ca22165621f65547732b3653233633227357c90db6e972f3154717950a46e33707b600022a40a4040aa1f01f20a67cb6e622d1a022919c22519922319800022a40a47621e2205f17ca6e51e916a1eb1305d04ea5be4ad48c1e047a6c522c6e622118f21f1871ef1221ed1212295f86067215ef6f35ed6ef5ba49d0e06e422565822365747632a36d3260dd6f63693253673240db6e91f57853707b600022a40a1f01f20a572e7357c965b22874b0e06e42256582236570db6e90dd6f636932536732474d35872f31573432b48f4f347148647649f0a46e30a77c771730c45948559c,
0x140c03b40d03d55c56677318568303f6d294b56e18755d9155750001bd6ab4227d600b2c72452c52442c32432c12420002ca2c86aa7d56f55f019d0dc7d22287910e17bf4414335840ae07468494b56e9155750001bd22a40440b7d40ae58543340a7d14407bf0e07d20dd6f607468494b56e9155750001bd22a4047357d36e85eb1820da6e422879100022a4040dc0e07d27714231023cf10841f0f24130c841b0e259d4854210fa1f07cb59947558d44c59546645830c59b47d1f31254542fb4482dc4502f07164f35b54884566c15ba49d7124e47064bc70e4d60a46e348a1d847e1b74861cb0ab60422c6e648e74b22118f21f1872295f82255f72235f64717c660672160471d6007155f87055ef6f35ed6ef03f6d236732436932547632a0a77cc6fe2ca4404325850ad6f82b03387cf36d32643a41957f09507468494b56e9155753707b60001bd22a40473540a0e17d100b2c720f2c520e2c320d2c120c0002ca2c868d7d075236530f36330e72e31443a41957f0950746843673243693250dd6f636e5dd0aa7303366c733172d32f72c32d72b1f26e51ef6361f16371ed6351e96331eb63494b56e9155753707b61f57850001bd22a73536c3384047cf7300ab7523366c733172d32f72c32d72b0dd6f636d31236931136731036530f36330e1f26e573432972e3141eb6341e96331f16371ef6361ed63536e5dd339,
0x13663da13b3d01111f06e51f317b1ef1061ed1051eb1041e91035c04ba5b64935d34f55b448b0a67db7052d96fb2b832f30632d3050a54dc3372f73332f53312f444744843d42271730c6f92af7112f858a0c458009f3385dd45346e48f35948834847c3394101af47231c40618a36f3134703155960ea74d72274671773a7005f66ff7306ed5ec6ec72e6e941c7b50da6e40dd7236081e42287910e17da14d01d51837400877243b41a3ce76357e09668c7644047d945948559c1022cb55e07468403f6d294b56e9155753d57ce14f5598df5722c87d81f57853707b60001bd22a4237dc5fe1f06da1ef5f11f35f31ed6dc0aa6e31f57850000094713303323360a432c32e0a67db6e51ef1441eb1181e910d1f11081f310a5c54c35b94995b74915b54890a66e30a54f371730c1ed6ca3385dd4761a04811bc4791a547519547318e4711860ab60436f74722c6e648e74b22519922319822118f21f1872291835fb7095f36fb5f06f75ef6f35ed6ef5eb6eb1f578500094a22a4584053cf0e17da7ca2215f521f5f45f06f747732b3653233633220e07d740b7d47357d33707b60001bd22a4234047d97ca2215f521f5f45f06f70e07d74227d66aa7d540b7d447732b3653233633227357d340576468d7d02cb55e03f6d294b56e9155753707b60001bd22a2c87d87236081e40dc7d222879100022a4044230e07d7001039,
0x10ad58443244119f5f16f540e0bc5884404451ac5f56fd4200f959a47c4571df60771f22a7de07468494b56e9155750001bd0dd1820397e100617f04a18107a54d3bd5613f818755d18568303f6d294b56e9155750001bd41c18217c40803b7e031c47348f7306ee6fb2b85ed18c3707b600022b0dd3390a543c7df6ea5eb1820dc7d22287900e16f75f17ca22165621f65572f3154716d91f27cb1f17dd0ab7c20a77cc3372ad6fe2ca6f82b03385dd36f32947732b36532336332243a4197357d357f0954407bc40b3c34053ab03800103b40d4237dc69321b14f5593d57ce8df5722c87d803d55c0746845496e156677318568303f6d294b56e18755d9155753707b61f57850001bd22a7de0051475df14902028b65a51c3803eb16f3d91345d14ec5bf4af7143047022d445647c44444059b0f95890bc48d3514211dd40f1aa47b66974b72060771f5f56fd0dc7d22287910e17c636d31236931136731072e3164704885b41080053a73ce35e51377014b01c14d01d5183740086a13ed65c6ab7d62cb55e5306a60075580a46e30ab7c23372ad14f5598df5720a77cc6fe2ca6f82b03385dd36f3297357d34407bc43a41957f0950746844053ab5496e140b3c303800103b40d4237dc56677318568318755d03d55c03f6d294b56e91557569321b3d57ce2c87d83707b61f57850001bd22a1f17dd6a814701451f386515,
0x17e90010397e103b7e61837b041d7e717d6b34077e54097e40aa7303366c733172d32f72c32d72b1f26e51eb6341e96331ef6361ed63503d55c03f6d240a0ad58443244119f5f16f54200f959a47c4571df60771f22a7de07468494b56e9155751f57850001bd1f00dd3387e87187473486031d04894e245346e5cc1615960ea07468494b56e91557522a7de3707b60001bd0dd1f30ab41d7e77e01837b00001bd40b40817c03b41c7e66ee73131c5ed18c47349543d4225b611458009f07468494b56e91557522a7de3707b60001bd0dd1f30ab4077e56f27333205ef19347549c43f42a5b811d5820a607468494b56e91557522a7de3707b60001bd0dd1f30ab4097e448c0aa7305b51093366c733172d32f72c32d72b1f26e51eb6341e96331ef6361ed6353397e240509657f41a43a1845ea6ea0dc6e40db6e972f3150e160322a7de07468494b56e9155751f57853707b60001bd1f014e4707e33204754977326f26fd2bf5ef19343f42a5820a64087e003a0010397e117d6b340709f58142243c7df1837b041d0ea59746e4527ae0a46e30ab7c20a748a3372ad6f82b003d55c03f6d240a0ad58443244119f5f16f54200f959a47c4571df60771f40509657f41a43a1845ea6ea0dc6e40db6e90e160372f31522a7de07468494b56e9155753707b60001bd14e4703397e205b17e6c05523d118755d18568303f6d240a,
0x17495b510933572f33172d32f72c32d72b1bb5eb2ff5b018568303f6d236b73f8df5567306ed40509657f41a43a1845ea6e80da6e40dd7eb4707e30e160322a7de07468494b56e9155750001bd1f014e1f37f032b4764a17356f46fe2ca5f019f3707b600022b0db0a73394417ef6f473432b5f019f4764a44404325bb1255850ad40b7ed4207ec07468494b56e91557522a7de3707b60001bd0db1f32c90ab7ee3fd41e7b356307e54c04a17e7af3d421b4414336923c31837b05840ae40d0b55874394421a35f26f803800103b7aa4190db59345f44e1c45fe70e4170d559145944c1bf5fc70a4150cf58f45344a1ba5fa70641d0ea59746e4521d060271618568318755d17d6b340709f58142243c18c5ec6ec22a7de07468403f6d294b56e03d55c9155750001bd0db2c942140b7ed74d6061df48c4f045647c5d117059b0f936b73f7306ed40509657f41a43a1845ea6e822a7de07468494b56e9155750001bd0db1f30ab4207ec41a57e09643a2af4046d96f84871f27950a46e30a77ea0ab7e933730b33330833130732f30632d30571730c3387e842210141e0f159c4845984744591e648b34d4551d747732b60972374971c60571b7356f607468494b56e91557522a7de3707b60001bd1f04710dd7eb7a05cf4e65bb4a00001f047648a41f0a77ea6da1ef5f11ed5f01f35f31f57850001f032c32e3303323360ab,
0x156e9155753707b60001bd1f01f24717f915c5cd4e21ec6de0aa6e30a54865b57f41f57850001f01f24714734754814890a67f815c5cd4e21ec6de0aa6e30a77f60a54865b57f41f37f048834848033c47432047231c74671773e7077326f17306ed0da6e40dd7eb4707e30e160322a7de07468494b56e9155751f57853707b60001bd1f014e7f74a047732b5ba7ad7356f43397ef5f019f4404325850ad40b7f54200f959a47c4577f317f07e5623fd41e0f15984744557b11f37f003800103b7aa4190db59345f44e1c45fe70e4170d559145944c1bf5fc70a4150cf58f45344a1ba5fa70641d0ea59746e4521d06027160da6e40dd7eb4707e30e160322a7de07468418568318755d03d55c03f6d294b56e9155753707b60001bd1f014e0a77f66c01837b018755d18568303f6d294b56e9155750001bd41c03917e42140b7f56e51ef1061ed1051eb1041e91031f57850001f01f25b57f474d48c7f16061df36b73f7306ed40509657f41a43a1845ea6e80da6e40dd7eb4707e30e160322a7de07468494b56e9155751f37f00001bd1f014e0a74577f37950a46e30001f04711f20aa0a67f26331e86e53393041ef16d1ed16c1eb16b7154ee5d14ed94b56e9155751f57850001bd1f01f245748c0a77f14ee48d74d7143046061df45647c59b0f94217ed40a0ad5844324417ef3386c70a66e33377300ab7ee0a54862c8,
0x14527ae4200f940a0ad0a46e359a47c5844320a748a4571df4551d744119f6f82b060771f60571b5f16f53386c70dc6e43377300db6e90ab48c72f31503d55c0e160322a7de3d036400655543a41957f09507468432d72b32f72c33172d5b51091f27fa40576468d7d02c95728de55914e7f72cb55e03f6d294b56e9155753707b60001bd1f04707fb00b2c72372c52362c12126a53f968f3b603a0010397e12c37501837b017d6b341d0ea40779d59746e43c7df4527ae4200f90a46e340a0ad59a47c0a77ea5844324571df48b34d47732b44119f3387e860771f74971c7356f65f16f50dc6e40db6e90ab48c72f3154717f941e0f15984745b57f44557b103d55c2cb55e18568303f6d20e160322a7de07468494b56e9155752c95723d03640065558de55914e7f73707b60001bd1f01f27fa00b2c16bd2c721a2c52195526bf6923c31837b040a0ad5844324417ef3386e73372ad3332ab3312aa32f2a932d2a86f848b0a67f82c323a17f07e6a63fe5623fd03800103b7aa41d0ea4190db4170d54150cf59746e59345f59145958f4534883484521d044e1c444c1bf48033c44a1ba47432047231c7467176027165fe70e5fc70a73e7075fa7067326f17306ed0da6e40dd7eb03d55c18755d1856830e160333557840576468d7d02c95728de55914e7f72cb55e03f6d25b57f441e0f15984744557b122a7de07468494b,
0x117c7fe3386c70a66e33377300ab7fd40709f58142243c18c7306ed5ec6ec0da6e40a54860dd7eb4707fb5b510933172d32f72c32d72b1f27fa40576468d7d02c95728de55914e7f703d55c2cb55e03f6d236b73f0e160322a7de07468494b56e9155750001bd1f07ff58f2c07fc17e0062c37501837b06923c318105154e3c240a0ad5844324417ef0a66e30a54865b510940576468d7d02c95728de55914e7f72cb55e3386c73377300ab7fd33172d32f72c32d72b1f27fa03800103b7aa4190db59345f44e1c45fe70e4170d559145944c1bf5fc70a4150cf58f45344a1ba5fa70641d0ea59746e4521d06027160da6e40dd7eb4707fb0e160322a7de07468418568318755d03d55c03f6d294b56e9155750001bd1f017c7fe6f473432b5f019f4764a44404325bb1255850ad40b3c36937fc2c123e2c37506a840517d6b34207ec2cb55e2c95728de55914e7f71f27fa40709f58142243c18c5ec6ec03800103b7aa4190db59345f44e1c45fe70e4170d559145944c1bf5fc70a4150cf58f45344a1ba5fa70641d0ea59746e4521d06027160da6e40dd7eb4707fb0e160322a7de07468418568318755d03d55c03f6d294b56e9155753707b60001bd1f00ab7fd00b2c721a2c52190002ca2c82c22c06937fc7e64090a603a00158342a0397e143e1931837b05ee6f217d6b341d0ea73332040779d59746e4757b443c7df,
0x11847306ed5ec6ec5ea6e80da6e40dd80303d55c03f6d20e160322a7de07468433863794b56e91557514f5598df5771f07ff54a0432c88023707b61f57850001bd17d0a68045f20aa6e33353000a57df3ea24043d4226a840958009f4200f94063b571530359a47c03a0014571df0397e160771f03d55c07468403f6d222a7de3386371f07ff94b56e91557556508318304654a0432c88021f57850001bd17d0a60dd80309f4063b558142203a00143c7df0397e10dc6e40db6ed73131c47348e5b71113d13660087723ce1075b44860a46e30a78010ab7c23372ad6f82b043a41951401457f09514600540576414b60d14d60f14960b68d7d003d55c2cb55e18568303f6d20e160322a7de0746844707e233863794b56e91557514f5598df5771f07ff18304654a0433707b61f57850001bd17d2c88026a10093a43ed1793eb16f5d34f55d14ed48f35948d35174d72474b7200dc6e40db8000e160322a7de0746840075585306a640576468d7d02cb55e52f03514600514b60d14d60f14960b18568303f6d294b56e91557514f5598df5771f07ff3707b60001bd17d2c80a78014ee48d74d7143046061df45647c59b0f94216b340709f58142243c18c7306ed5ec6ec03d55c07468403f6d236b73f22a7de3386371f07ff94b56e9155751f57850001bd17d4040a70db8004ee48d74d7143046061df45647c59b0f94216b3,
0x14b55b648e5b44860a46e30ab7c23372ad4050966f82b057f41a48033c47c33947231c43a18473e70773a7007306ed5ea6e807468422a7de4707e233863794b56e91557514f5598df5771f07ff0a78083707b61f57850001bd0db80921b3d57b32c87fc41f3fd2c158f56307e54c04a17e0061810516923c354e3c20380011837b003b7aa41d0ea4190db4170d54150cf40a0ad59746e59345f59145958f4535844324521d044e1c444c1bf44a1ba4417ef6027165fe70e5fc70a5fa7060da6e40dd80703d55c18755d2cb55e0e160322a7de0746843386371f07ff2c375017d80618568303f6d294b56e9155751f57850001bd0a780800514703514902014d01d14b01c52e3a451c3805183740086a13ed1793eb16f3d51243d91345d34f55d14ed5bb4a05bf4b048f35948d35147732b47b66974d72474b7207356f60075585306a614f5598df5773707b60001f10a70dd8072406a84093eb16f4200f95d14ed59a47c03a00148d3514571df0397e174b72060771f0dc6e40db8050a68042c880218304656508354a04303d55c03f6d20e160322a7de07468494b56e9155751f07ff3707b60001bd17d80641a57e09643a1844048005ea6e807468494b56e91557522a7de0a68040001bd17d0db80521568f3b43d01110380015b648e03b3b50a46e340709f0ab7c23372ad4050965814226f82b057f41a47231c43c18c43a,
0x10aa6e31f57853707b61bd80c0000a622b0753390080a447180f6da1f15f21f36e01ef1441ed1293352ac3367c232f2a932d2a85c54c65bd4ac6f82b048033c47832d43a18473e7077366f95ea6e80da6e40dd80d3ec6a15306a614f5598df55500735d1f57853707b600022b0e03390080a40ab4713ce80e7e933730b1f15f242265d3353093332ed3312d032f2c232d2c15d24f871730c70f2f07032d36ff2c948f3594591e64511ca4451ac44119f74d7246097236017135f56fd5f16f53707b600022b3390a40ab3ed0dd80d80b94b56e9155750001bd80c6e30ab5f20a54863353095b51073ec6a13cf77200980a71730c4591e66097230dc6e40db8090a78085306a64707e214f5590075583386378df5771f07ff0e160322a7de0746841f57850001bd94a80b00b2c72372c52362c12122c92116a53f968f3b668d3ad03a0010397e11837b040509640709f41d0ea57f41a58142259746e43a2af43c7df4527ae6f84870a47db3ce35e03d55c2cb55e32d72632f7273317283337294707e251377014f5598df5772c375017d80618568303f6d20a780840a0ad58443244119f5f16f53373027153033386371f07ff4200f959a47c4571df60771f0dc6e40db8090e160322a7de07468494b56e9155751f57850001bd00980a6a814d02914701452338a51f3865153660087723de1453da13b3d01113ce1075c44c05c0,
0x112c40611340410968d7630020001f27952cb55e18755d0057a71f110714d6cf91556d0075583e70e83e30da3db0c33d30a53cf0948df5731ba0071b90cc1b70b11b50a159746e5c84ce59345f5c44c058f45358b4485bc4a658743958342a5b648e5b448657f41a4521d048434244e1c448033c44a1ba4461b147832d4421a343e19347231c47031543a18460271674270f5fe70e73e7075fa7065f66ff7366f95f26f85ee6f07306ed72e6e95ea6e80da6e40dd8110a48101bf56394b5801b37a40e16033707b61bd80c0000a622b07533900881258628c00a14800529120528f20414b03128b1ed14701466f39852b39765936251536100400014d6cf29355a14f5590036e20073998df5733e40e03d86b53d109d3e70e81b70e51ba79c59446558844058142259746e4551d74511ca4451ac44119f43c7df4527ae60571b6017135f56fd5f16f51bf56394b5801b37a41bd80c00022b0753390080a50dd8110ff59c4841ba79c4591e64551d744119f3ed80d60972360571b5f16f50dc6e40db6e972f31547180f0aa6e31b37a40e16031bd80c3707b60000a622b0753390080a48106e03365f31f26de6f82b01ed5f048033c47432047231c43a1843312b373e7077326f17306ed5ea6e86fa2b90da6e443c4210dd80d58167e3ec3a91bb5730065558de5591f110814e7723ce80e5b548d1bf56394b5801b37a40e1603,
0x10075588df5731ba8141f57853707b61bd80c0000a622b0750dd2903d281a00103b3db0393d155406155305b00003c03e41040f17f8193cd03a0015500570396c018000603d55c18755d18568300091403e40c40b42117c18217e8183b003e77140566142330b42130241f2fa41b2ef4132db40f2d27154ec7134e570f4d77074bd7036947174f441c66b3366e75d016f5ce1655ca1575c21405be1345d217933562f1f08163332b43312b30ab4e232f2f332d2f26fa48f5cc4db7104dc94b58054976918755d91556d8df57347b66947f33a73d70448734674571448b34d74971c48d35174b72048f35974d7244883487467183707b61f578500022b1bb2ff3383ce3ed0dd3d93dd3e53e93eb3e76024730a58177303366d71f26e51e962b1eb62c1ed62d1ef62e1f578500094a1bb3380aa3301f08167301f27953366e71f11073352ac5b44866f84870000a63383ce0a532c32e0aa33033247181579c4551d744119f60571b5f16f50dc6e40db8131b37a40e16031bd80c00022b0751ba8140071b90cc1b70b11b50a158f45358743958342a44a1ba4421a343e1935fa7065f26f85ee6f01bf56394b5801b37a41bd80c00022b0751ba0db8131715d14ec42040a48d35156508774b71e1840067143046061df17f07118306917d04345647c18105755d3ee5593e754b3b959b0f75513d003e7643eb6a941815341414740c,
0x10040000036e23e40e05944654511ca6017133d86b55884404451ac5f56fd1b75e92fb5a91b37a41bf56394b5800095fc0075584201705d04f048d35174b72018568318381b40911d5b949c4743207326f25ef19343f42a5820a540a1255ba4a447732b7356f603f5ff91556d8df5731ba8143707b61bd80c00022b0750dd3d30ab1f303b81c3be69021803a0012c869f0393c22c75972c359554f05203d55c0009143d303e40b40818381b00103b3e80393c255a06f54f05218281817f81917d6b342017040a12540e13541113e40d12d03f5ff41714e4071141f26e51f11125c74cd5c14bb5bd4ac5b74955d04f05ba4a45be4b30aa6e30a581747c33947832d73a7017366fa5f71b15f31a348233f47231c44744844343974070c7306ee58a0c35860b45fd1bf5ed18c3da3843d637744d45943d4226621fb65e1f65900d458009d28e00a3e038b3d036128b58452402a5140141460056031d014b66845346e14901928d1f15960e851736865b3693e67a72fe5eb29355a14d6cf3cf77203d55c91556d1e962b1eb62c1ed62d1ef62e3398123ec6a15306a614f55947b66947732b7356f648d35174b7203dc0c658c44b4491b65f97033e80ef5984744551d760571b3ea0f759a47c4571df60771f0040000036e23e40e05944654511ca6017133d86b55884404451ac5f56fd1b75e92fb5a91b37a41bf56394b5800095fc,
0x122b0750dd81f76518305218105118504e54e3c954d3c14043b003e77142130240b2c841f2fa41b2ef4132db42330b4082be7154ec6ff49f7134e570f4d77074bd7174f43366e75d016f5ba1245ce1655ca1575c21405d217933562f32f7271f08163332bd3312bc32d2ba6fc4970a46e30ab81d4743207326f25ef19343f42a5820a52fe5eb1e962b1eb62c1ed62d1ef62e33981294b5803ec6a15306a600755854976918755d91556d3cf77214f5598df5730095fc47732b7356f647f33a73d70448734674571448b34d74971c48d35174b72048f35974d7243d40ab58443244119f5f16f53dc0c658c44b4491b65f97033e40e05944654511ca6017133e80ef5984744551d760571b3ea0f759a47c4571df60771f1ba8141f57853707b60000a622b0750dd3d381e05b17e6c05523d103800103b81c18381b18568340911d42017040a12540e13503f5ff1f26e51f111b5b949c5d04f05ba4a45be4b303d55c18755d91556d8df57347b66947732b7356f648d35174b7204743207326f25ef19343f42a5820a51ba8141f57853707b600022b0751e81ea1ec1ee0dd3d30ab81d18c43d79d5ec6ee3d036173131c5140144734951460055b611414b60d14960b4066b317c00618105154e3c76937fc2c16bd5526bf17f04a2c92182c321654d3bd6913be14f55914d6cf03d55c18755d2cb55e44119f5f16f54551d760571b,
0x174270f48834874671748d35174b71e6061df45647c59b0f73eb6a90020000057a73d30a558342a43e1935ee6f00075583e30da59345f44e1c45fe70e3db0c358b4484461b15f66ff3e70e859746e4521d060271614d6cf0095fc8df5731ba8141bd80c3707b61f578500022b0751e81ea1ec1ee0db0ab82000617f05b1830521810515523d154e3c203800117d6b303b7aa18568340711441915441714e41d16141514842017040a12540e13503f5ff1f26e51f115f5b74955c94d45c74cd5c54c65cd4e25d04f05ba4a45be4b30aa6e30a581747231c7306ee5ed18c43d42248434248233f48033c58009d74271074070c73e7083d03615ff1c45fd1bf5fb1ba51401448834844f45f44d45944b4531460057467185920da5900d458e0ce14b01c6031d03e23903e038c3de38851837245346e66a2016682006661ff65d1f51490195960e829081a5173683e67a73d381e0040000036e23ea0f73e80ef3e40e03dc0c63d86b53d40ab59a47c59847459446558c44b58844058443248d3514571df4551d74511ca4491b64451ac47732b44119f47b66974b72060771f60571b6017135f97035f56fd7356f65f16f51bf5631b37a42fe5eb14d6cf1b75e92fb5a93cf77203d55c18755d91556d1e962b1eb62c1ed62d1ef62e33981294b5803ec6a15306a614f5590095fc0075588df5731ba8141f57853707b61bd80c0000a6,
0x117f04a5613fc55d3ee5593e75553df5513d054b3b954d3c141c16041815341414741013d40c12c40811c40611303e7640700025cc4db5c84ce5c44c05c04b55bc4a65b84965b648e4046d906f41248834848434248033c47c33947832d47432047231c47031543a18474671774270f73e70773a7007366f97326f17306ed72e6e95ea6e807356218755d3386c733172d32f72c32d72b00755830000c2fd5aa2f75a72fb5a92ff5ab0758212f95a830356494b58014d6cf57f09368d7633cf77214f5598df5732cb55e9155793707b60000a622b0a51f33361bb0080db8228161f111a3312bc5b84966fc4970a46e30ab8203d30a558342a47432043e1937326f15ee6f00da6e40dd81f1ef62e1ed62d1eb62c1e962b3398120095fc1ba8140e160394b5803707b61f57850000a622b0758210625553da1800066986b118305d5523d117f81940e1355be4b347b6957396fc5f41ac4444405896b53d937b6611f728c7a93d40ab58443244119f5f16f473432b4764a45bb12540b3c36937fc2c92402c123e6a84052c375003800117d6b303b7aa18568341113e40711441915441714e41d16141514842017003f5ff1f26e51f116e5c14bb5b74955c94d45c74cd5c54c65cd4e25d04f01bf5631b37a41b75e92fb5a994b58003d55c18755d2cb55e91556d47231c7306ed47c33973a70048033c73e70748233f74070b484342,
0x142103e3d306f40800517e82a82514901917f8245173683e67a70040000036e23e40e059446006e00207182841d2916db82718382603d55c91557900755814d6cf8df57347348f6fb2b80000720740a51f33391bb30100843c44644a45145247840b40f42103e3d93d28292754108196cf44617e6bb03d55c9155790000a51f333930144647847240b40f42103e1820718280000057a70036e23e70e83e40e059746959446006e00207146b0075588df5730000720741bb0084514523d93d26db8270000057a70036e23e70e83e40e059746959446006e0020714516da2916d227d41c3f84143e303a0010393c256007b55806954f0520075588df57300007207403c1bb30100844a45145240b03e3d93d21838263f856007a03a0011808230396c003d55c18755d1856830009141bb30114c43c40b42103e06f0053e714841c17e18282500b2c92392c72372c52366a53f903a0010393d12c35902c158f55305b03d55c2cb55e00091440f03e3e741c17f8240145153611460053d109d14b60d58141d2c92396c42556a53f94066b303a00117c0060396c003d55c18755d14f5598df5731856830009141bb30114c43c40b42103e06f0053e714841c18218017e82335148c4ec74b71e7143046061df45647a5d01716de29f42040a5650873eb6a90020000057a73e30733e707c3d304e3db06418400618306918105717d043,
0x14833707b600022b0a51f333930159c0db07145982d00206f47e0714154581e543b1856087255eb6eb07356294b58000022b07459c57f0e182c0010393d103b3bd55305b54c04a17e82a0040000036e240925a3e40e06c742559446006e0020714265820a53d28293d86ba03f69e42017041e16640e13540a1255d04ea5ce4e35be4ad5ba49d48c35048a34c4894dc4863454854cf4834c847d4b647a33647549747348f47131647632a74a34f74834b7112f874434470d2eb70b2e87052d97383356fd2bf6fb2b848e74b4796c472f3137343294581e54561de4541d64531d14501c944f1c544d1c044b1bb4471b24441ab44019e43f19443d18d43b1852295f82255f72235f62215f521f5f436e5f960872560672160471d6037196007155ff7115fd70d5fb7095f77025f46fe5f36fb5f06f75ef6f35ed6ef5eb6eb0e06e40db82214d6cf36373b36573c36773d36973e36b73f36d7400735620a46e303d55c9155793386c733773033172d32f72c32d72b0075588df57330000c2fd5aa2f75a72fb5a92ff5ab0758212f95a830356494b5803707b60000a622b0aa0dc1f01f31bb00882b3613d109d51401458141d1460056c425514b60d14960b4066b317c00618105154e3c76937fc2c92182c32166913be03a0012c16bd0396c05526bf03d55c18755d2cb55e14f5598df57318568318381b0009141bb30114c43c40b,
0x18340071b90cc1b70b11b50a11b309858f45058743658342658141e44b1bb4431a443f19443d18d5fb7095f36fb5ef6f35ed6ef1bf56394b5801bd80c00022b1ba0710e183367e1b308f58041b57e41243c18c43a1845ec6ec5ea6e80da6e40e18311bf56394b5801bd80c00022b0dc1ba06f8320071b30f31b50b71b90aa1b70a959a47658843a58442b4561de4441ab44019e6067215f46fe5f06f71bf56394b5801bd80c00022b1ba06f0e183102414800514701414d03214b03151f38651536652b39b3da0c23d07a23e668b58a44258041b06e00207182f6e02a742282e41614d41414740c12c40811c0393ab5c64c75c44c05bc4a65b84964046d94521d048233f48033c4461b147832d47432043c18c47031560271674070b73e7075f66ff7366f97326f15ec6ec72e6e90da6e40e182c1b30fb57e09459d0ff5496e13ce35e3ed3aa18569000882b5137705306a630000c14f5592ff5ab2fd5aa2fb5a92f95a82f75a78df5730735621bf56330356494b5800758210a46e318755d9155793386c733773033172d32f72c32d72b1bd80c3707b60000a622b0aa0dc1f01f31bb83048245982d00022b0a51f333930159c0db6e107182f00618105717f04a5513d054d3c103e00103b40d18368e17d68f03d55c56677318755d00091418403840940d41541742282e4f448f3595d217b74d7224222a671630d6081e66e0,
0x11b783883500969018483642317b4211715d34f45d14ec48f35948d35174d72274b71e71630d6081e67143046061df45848145647959c0fc59a0f491557940811c5b84964743207326f140c12c5bc4a647832d7366f941013d5c04b547c33973a7004141475c44c048033c73e70741614d5c64c748233f74070b4181535c84ce48434274270f41c1605cc4db4883487467173707b600022b0a51f33390710db4051b58373ab03882e5496e118755d00091440540940d4154174221848360000057a70036a93ea0873e707c3e30733db0643d304e56440a5613fc55d3ee5553df54d3c114d6cf00755803e6838df57100091440941141941d4200081858350000036a90057a714d6cf0075583ea0873e30733e707c3d304e3db0648df57118482e0393ab56440a5613fc55d3ee5553df54d3c15493b103e68600968718168217d68142317b42117141f1675d34f45d14ec5cf4e548f35948d35148b34d74d72274b71e74971a71630d6081e67143046061df6041d77122fc45848145647945447259c0fe59a0f65980ee03d55c9155794061135b648e47231c7306ed40811c5b84964743207326f140c12c5bc4a647832d7366f941013d5c04b547c33973a7004141475c44c048033c73e70741614d5c64c748233f74070b4181535c84ce48434274270f41c1605cc4db4883487467173707b600022b0a51f33390710db4051b9,
0x15f46fe5f36fb5f06f70e06e40db6e972f3154717f21f38390a46e31f57853707b60000a622b0aa0dc1f083a0000036e20057a73d805e3e40773e707c3d304e5523d755e3f35613fc54d3c100755800969003e6838df57118483642317b41b15940f1365d34f45cb4d75bf4af48f35948734647b69574d7227457127396fc71630d6081e670e2f16001ca5f41ac7022d445848145046344443d59c0fb5940dc5880b61b20071b78381b58371b983441c16041614d41414740c12c40811c5cc4db5c64c75c44c05bc4a65b84964046d948834848233f48033c47832d47432047031574671774070b73e7077366f97326f172e6e90da6e40e183307000206f8321bb8303386c733773033172d32f72c32d72b9155790735621bf56394b5800758210a46e33707b61bd80c0000a622b0aa0dc1f01f383983518483600968718168217d68142317b42117141f1675d34f45d14ec5cf4e548f35948d35148b34d74d72274b71e74971a71630d6081e67143046061df6041d77122fc45848145647945447259c0fd59a0f55980ed03d55c9155794061135b648e47231c7306ed40811c5b84964743207326f140c12c5bc4a647832d7366f941013d5c04b547c33973a7004141475c44c048033c73e70741614d5c64c748233f74070b4181535c84ce48434274270f41c1605cc4db4883487467173707b600022b0a51f33390710db405,
0x16e40e183f48f4f25d31783ed3aa0087723ce1075b448647031572e83e5306a614f5598df5771f083a0758210a46e33707b60000a622b0aa0dc84074b2295f82255f72235f636773d36973e36d74000022b48e0e183f82517f82414901941d2911838265173683e67a76db8273d383d03f41156677318583c42029e40e26c40a2604222a630000c2ff5ab2fd5aa2fb5a92f95a82f75a76de4776cc43b6c842c1ba8316e047f06e00207183b0040000036e214d6cf3e41563d81330093aa5ca4d55be4ad3ec17848634547a3365d24f274434473833548e74b4581e54561de4531d14501c944b1bb4441ab44019e43f19443d18d2295f836e5f96087256067216037196007155fb7095f46fe5f06f75ef6f35ed6ef0e06e42256582236570db6e936773d36973e36d74007356230356494b5800075585306a614f55903d55c18755d91556d8df5773707b600022b0740a50dc1f172e83e0010393d103b3bd55305b54c04a17e82a40925a6c74255820a503d55c00091443c43e14c00506f1bb30140b40f42103e3d383d41156608e03e6830009143ed42318583c7a73e70e83d30a559746a5834261ba83343f1945ef6f34531d160371900022b0e100507183b6e51ed6ca1ef1221e916a1eb1305d04ea5be4ad5ba49d47932e48c35047a33647632a73732c74a34f7383357343294431a44561de4441ab44019e36e5f9606721,
0x124d43a1844052ae5ea6ea6f948872f3153707b600022b0a50dd5b506f33730147084731547148772e6ea6f984541c66b41f2976031d040f26d5eb1846dd4714534676cd43c43b6d45980eb5970e35880b61b27a258041b06e00207184403b40d4232a730000c2ff8432fd2a32fb2a22f92a12f72a06e184243c18c5ec6ee73131c7154ec47348e5d016f5b71113ea3a43e639a3d136652f03552b02f5140140735621bf56330356494b58044119f5f16f54451ac5f56fd4511ca6017134551d760571b4571df60771f48d35174b7204591e660972356677318569018755d32d72632f7273317283337293707b61bd80c00022b0740a50dd9140091f13341478463fc03e7575606604213024042ad3366e73392af03d55c00091432c32e3303323343e771403a43a40e41e41d6f98450071bb0f81b90df1b70b81b50a81b30a759b47959546358943d58542e1bd80c0001be4404444504563eb07184400207147a06f41c6de29d6c52520000720744563d03eb43d2ff8430fb1b27a259d48058041b06e0020714821bd80c0000721be0744583d043d6e18426a814701451f3865153663da13b3d01115c04b55b648e47c33947231c73a7007306ed3707b60000a514e00914c1f10db8416a814d02914701452338a51f3865153663de1453da13b3d01115c44c05c04b55b648e48033c47c33947231c73e70773a7007306ed0da,
0x15f670173b33947d4b55c113b3db38651e6a81478465b410833572a33372933172832f72732d7260735621bf56394b58044119f5f16f54451ac5f56fd4511ca6017134551d760571b18569091556d3ce35e51377014f5591bd80c3707b600022b0740aa0a50dd8de00914c1f184e2762fa00c6d14492f959f58c0c51b40071b784b30184a2ff2722fd2712f726e1bb0c21b90c11b30be6ce44358a4421bf56330356494b5804491b65f97031bd80c00022b0740a50dd91418432c32e3303323345b53da44706f84d00617f07917d07800018618418018256184c66d2fb5a200094a0742fc2fe3001b784b00618307b18106217f06117d0435613fc5553df54b3b903e00103b40d4232a76e148059c0fc1b40071b784941c8480393ab4042ad6f84874708474102744451ac5f56fd4551d760571b4571df60771f4591e660972303d55c5667735496e118755d4062b66fa48f47231c7306ee5ed18c3366e73397df43d41b58167e1bf56394b5801bd80c3707b600022b0a50dd91418432c32e3303323345b506f6cf1b21b81ba30184a00618307b17f0615613fc5553df03e75718168c17d68142129f41f29740f26d6df4786dd4716cd43c59a0f55980ed5880b803d55c18755d00044445445691418406f40730141140541d1b78491d045346860266b6db2903707b600022b0a50dd32c32e33033233406f30141c8484136c3,
0x16321f373033669330000c1ba67e2fb2513397ae2ff25f2f925b58041b6c441c45368b6c97981bf5633035641e91741eb1751ed1761ef1771b30be58a4422f726e2fd2716ce44306e00207179e4551d760571b44119f5f16f507356294b5801f57851bd80c00022b0740aa0a50dd5d23d53e644743d85585344685043c7df3386c733773033172d32f72c32d72b1f26e51f184e0735621bf56394b58044119f5f16f54451ac5f56fd4511ca6017134551d760571b4571df60771f1e91741eb1751ed1761ef1771f578500022b0740aa0a50dd5d28de00914c85400206f44207142e58b0be5840a71b28520001be0744404444504544568de00914c07243d4478530a81b484f58542e07000206f85114f5590000721be0744404444504544568de00914c43d4471b28526a814701451f3865153663da0c21ba67e3d07a258a44258041b1bd80c0001be14e00914c43d4471b206f85133947d4b673a7017052d95f71b13707b600022b0a50dd33944685003352c3a01480053e90f01475df14b01c1ba00728b65a5183741b90df1b70b83eb8445994723d579e59546358943d3ce35e5137700053a73ed3aa5306a614f5591bd80c0001be4404444504544568de00914c1b21b407184f03352c3a01480053e90f014b01c1ba0075183741b90df1b70b81b50a81b30a75994723d579e59546358943d58542e07000206f84d4461b1,
0x141f2975f31a35ef1935eb1847306ee3006896e14806df4786dd47144343443f42343b4125ed18c2fd5a659c0fe59a0f65980ee5870b25830a357f09243d41b1b800758167e1bb0cd1b70cb1b50ca1b30c92ff27b2fb27a2f927958e44d6d244e44a1ba5fa70873f33c4818583332d632d2d57044b647c33973a7013398505f71b144785706e00207179e3e739b3df38a3d437452a03252202951901d14c8541856900735621bf56394b58044119f5f16f54551d760571b4571df60771f4591e66097231e91741eb1751ed1761ef17791556d1f57853707b61bd80c00022b0740aa0a50dd5d28de00985a00618368e18168217f68017d6810393ab40c2cc4082be4042ad4062b603d55c5496e118755d00091418441e4204224156fb6f96fd7013378597301f26e53366e71f11453352e13312df32f2de5c44c07084c11e91741eb1751ed1761ef1771f57850000aa0a55d23de33832c3324818587301f26e53366e71f11453352e132d2dd5c44c07084c148033c73e7085fb1ba44b44d58f8563332b43312b332f2b26fa48f47231c7306ee3397df5ed18c43d85558a4421bf5631e91741eb1751ed1761ef17706e00207179e4551d760571b44119f5f16f507356294b5801f57853707b61bd80c00022b0740aa0a50dd5d23d53de3e64478570071bb0cd1b70cb1b50ca1b30be1b90c11bd80c0001be3de58b58f8566e51f1,
0x12a32fb2a22f92a12f72a00003023ed3006e086200c2ff5ab2fd5aa2fb5a92f95a82f75a730356400094a0743001bb86100c2ff5ab2fd5aa2fb5a92f95a81ba0072f76c31b96271b76261b56251b36241bf5633035641bd80c00094a0749143001858603c954f05340b2613d579e6c942f07000206f85e3d104854b3b903e68318485d0735621bf56394b58044119f5f16f54551d760571b03d55c18755d1bd80c00022b0740a50dd9145486ab1f342245343d44740730185f7a21b30e358041b5964671bd80c0001be45343d3d006f85e3df4102745540616ce44317e00606e00218107f0714735634036dc29741e85c18385b17d04354b3b94043b003e00103940c56677307356294b5804551d760571b32d72b32f72c33172d33372e33572f03b40e00022b0740a50dd03c1865486ab1f342244740730118485d42f0700026c826106f84840a3c941d68c54f05118000617f07e56240207356294b58044119f5f16f500022b0740a50dd03c18632c32e33033233430118403f40517c18241e85c00207142f06f8486c826141d3fc40a3c956007b54f05207356294b58044119f5f16f532d72b32f72c33172d33372e33572f00022b0740a50dd1f330103f18385b72a1f06e53346e71f36c73378597004a76fc4976f84873312b332f2b247832d4743204703156fa48f7366fa7326f272e6ea47231c41427c4232a742129f,
0x16ea5eb18443b6d03cf77200986614f5598df5731ba0071b30e31b909b1b709a1b509959646758041b3e668b0735621bf56394b58044119f5f16f54451ac5f56fd4511ca6017134551d760571b4571df60771f32d30532f3063313073333087174f45d28650758210a46e348f35974d7240dc8403707b61bd80c0000a622b0aa43d45344706f86703252b39b14c8530000721be07444044445045445643d4473e78de00986625440785f6c441c30086344685043c7df4527ae6aa7d55496e13386c72cb55e18755d06e00242317b33773033172d32f72c32d72b91557907179e1f26e53ec3a93d43731f15772c95721855710065558de8641ef1771ed1761eb1751e917407356294b58044119f5f16f54551d760571b4591e66097231bd80c1f578500022b0740aa0a50dd5d28657a23d178c1b30a75804203d579e58542e07000206f41c6c525440785f30086344685043c7df4527ae3386c742317b33773033172d32f72c32d72b1f26e51f11796aa65c5497693ec6a13cf77200985a2cb55e18755d5306a691556d14f5590075580735621bf56394b58044119f5f16f54551d760571b4591e66097231e91741eb1751ed1761ef1771bd80c1f578500022b0740aa0a50dd5d28de86467e1b30e358041b59646706e0020714826e08621bb8610735621bf5633035641bd80c00094a0744583ed45343d30086300c2ff2a52fd,
0x18df5770005d33cf1f186f0071b90df1b70b81b50a859546358943d58542e07000206f41b58167e1bd80c0000721be07444044445043d1ba1b286e6323366931f08163008611f578500094a0740aa0a53303381bb86d0071b90df1b70b81b50a81b30a759546358943d58542e07000206f86b1bb86130186a7044b647c33973a7013398505f71b14478680735621bf56394b58044119f5f16f54451ac5f56fd4511ca6017133313077174f45d28650758210a46e348f35974d7240dc8401bd80c3707b60000a622b0aa43d45386c0e31b267e59646758041b1bd80c0001be43d4531ba06f86b6323366931f08161ba0071b30e31b909b1b709a1b509959646758041b06e0020718690735621bf5631f57851bd80c00094a0740aa0a544044445033043d45344633870530186a6933372d71ba0074112751b90df1b70b81b50a81b30a76cf44659546358943d58542e1bf5631f57851bd80c00094a44044445044633870530107186902652038714c8530086a15306a614f5593ed1003dd0c78df5551ba0070073731b90df1b70b81b50a81b30a759d4813d579e59546358d44a58943d58542e07000206f8670735621bf56394b58007582144119f5f16f54451ac5f56fd4491b65f97034511ca6017134551d760571b4571df60771f4591e66097230dc8401bd80c0000a622b0aa43d4534478682af3388156f848747031572e,
0x14b347b6690095fe0075588df5773707b600022b0ab0dd1f106f1461b78750071b70911b50901b30be1b90c11bd80c0001be58b1ba57f8740071b90921b70911b50901b308f57e41206e00207179e43a1843d478c5ea6ea0093aa72f3155306a647181514f5593d01113cf86f3ec1788df5771f08725b648e47231c1bb86d7306ee3397df5ed18c43d87033330833130732f30632d3057174f45d286548f3594551d744119f74d72460571b5f16f50dc8400a46e30735621bf56394b5800758211bd80c3707b60000a622b0aa87300207141e06f41258009857f08f43a1841b20075ea6ea1b962a1b76291b562872f3151e86e54717f20735621bf5631bb86d94b5801eb10e1ed10f1ef1105b648e47231c7306ee5ed18c1f38713397df43d87033130732f30632d3057174f45d28650758210a46e348f35974d7240dc8401bd80c1f57853707b60000a622b0aa1f08726c73377300000aa32c32e3303381f38716c73377301f26e51f186f1ef1063ce8155b44861ed6dc47031572e6ea5eb18443b6d407142e5840a71b286e1bb86d1eb15b1e915a5cc4db4883487467183397ae6031d045386c0735621bf56394b58044119f5f16f54451ac5f56fd4511ca60171332d30532f3063313073333087174f45d28650758210a46e348f35974d7240dc8401f57853707b60000a622b0aa43d8703aa0087725306a614f5593ec178,
0x10036e207179e0075583e41563d41233d81330095fe3345f28df57707356294b58044119f5f16f54551d760571b5be4b347b6695ba4a447732b7356f65ca4da4873467457143707b61bd80c00022b0740ab3380dd1f18797015f71b173b33944744247d4bb58b0c15c013c1b80073da3831b787551e6a81470141b58765153613d11125b749547231c7306ee5ed18c43d86e1bf5634451ac5f56fd4511ca60171314f55914d6cf06e00207179e3d41235ba4a447732b7356f64551d760571b44119f5f16f507356294b5800040000036e23e41565ca4da4873467457143d81335be4b347b6690095fe0075588df5773707b61bd80c00022b0740ab0dd1f11ba1b28786303008611f578500094a0743381f13351bb87758628c00a1480052911ff28f1f614b01e66738865f37751b3763df1463d712b5c54c65bd4ac48033c47832d73e7087366fa5fb1ba5f31a344b44d44343458f0ca5870b014f55929355a14d6cf14701451536128b1ed6593620040000036e23e41565ca4da4873467457143d81335be4b347b6690095fe0075588df5773707b600022b0ab0dd1f106f3d01b587666814a0052911ff14901928d1f166738851736865b3693df1463d311b5c54c65b949c48033c47432073e7087326f25fb1ba5ef19344b44d43f42358f0cb5830a214f55914d6cf0040000036e23e41565ca4da4873467457143d81335be,
0x10396bc73a7013e92955f71b12fe6896dd4714474422fd5a62fb5a52f95a45980ee58b0c194b5804551d760571b40e1355be4b347b66940a1255ba4a447732b7356f641e1665ce4e848b34d74971c4201705d04f048d35174b72003d55c18755d2cb55e18568303f5ff9155793707b600022b0740ab0dd1f317c06f41c3001b987d0071b90aa1b70a91bd80c0001be1b21ba1b458587c00b2c52362c72216a53f96963d603a0012c961b2c158f55305b0397ab17e0063d525f18362018161d2fe6892fd2872fb2763012616d94626d14496c942d2f959f5940dd58c0c55840a803d55c18755d2cb55e2c37501856831bd80c00094a07444044845091403e40f40b41f17c06f41c1b587b6b06993dc41d16141113e5cd4e25c14bb2c961703a00148834847c3395526bf17c0060396c074671873a70117f61818361f18161c2fe6896031d02fd2875f71b12fb2683012612f925b4534676d94624474426cd43c6c942d06e00207142e5970e35940dc58b0be5880b65840a707356294b58044119f5f16f54451ac5f56fd4511ca60171340a1255ba4a447732b7356f64201705d04f048d35174b72003d55c18755d18568303f5ff9155791bd80c3707b600022b0740ab0dd1f31b387a7a73e715f3d311b5cd4e25b949c4883484743207467187326f26031d05ef19345346743f4235970e35830a01b28781bb87700400006e002,
0x168303f5ff0aa8739155793707b61bd80c0000a622b0dd1f317c06f2f81b78800071b90fe1b70fd59d4806e02a730087e1b587b41d1615cd4e24883487467186031d04491b65f97034591e660972342217a5d24f848f35974d72440e1355be4b347b66940a1255ba4a447732b7356f641e1665ce4e848b34d74971c17d6b34071145b749547231c7306ee5ed18c43d86e1b387a4511ca6017134451ac5f56fd44119f5f16f51bf56307356294b5804201705d04f048d35174b72003f5ff03d55c9155791bd80c3707b600022b0740ab0dd1f31ba06f45287f7aa03a00141915441714e4151480396bc5c94d45c74cd5c54c63e929548434248233f48033c2fe68974271074070c73e7082fd28d5ff1c45fd1bf5fb1ba6dd4716db46944f45a44d45444b44d2fb5a22f95a15980ed5960e55930d85910d158f0cb1b60071b987d4551d760571b18755d2cb55e1856831b587b41d1615cd4e24883487467186031d017d6b34071145b749547231c7306ee5ed18c43d86e1b387a4451ac5f56fd1bf5630735624201705d04f048d35174b72003d55c41e1665ce4e848b34d74971c40a1255ba4a447732b7356f640e1355be4b347b66903f5ff9155794511ca6017134491b65f970344119f5f16f594b5803707b61bd80c00022b0740ab0dd1f31ba06f45230087e00617f81918307b18107a41113e5613f85c14bb03a00147c339,
0x14ac3e929547c33947832d2fe68973a7017366fa30128a5f71b15f31a36dd4716d94624474424434342fd5a62fb5a55980ee5940df58b0c15870b21b80071b78801b50e42f928b5964676da46845287f4551d760571b40e1355be4b347b66940a1255ba4a447732b7356f641a1585ca4da48734674571441e1665ce4e848b34d74971c2cb55e2c375017d6b34071145b749547231c7306ee5ed18c43d86e1b387a4511ca6017134451ac5f56fd44119f5f16f50758211bf56307356294b5804201705d04f048d35174b72003d55c18568303f5ff0aa8739155791bd80c3707b60000a622b0dd1f31ba06f88100b2c92112c52323ce35e2c122d2c722b6a274f0086a169f3e969d3e468d3ad03a0015137705306a641714e41514840911d40510a0396bc14f5595c74cd5c54c65b949c5b548d3e92958df57448233f48033c4743204703150073a92fe68974070c73e7081836217326f272e6ea3ed8622fd2935fd1bf5fb1ba30126d5ef1935eb1846e14806dd47144d45444b44d6cd43c43f42343b4122fb5a259c0fd5980ed5910d158f0cb5880b85830a257f09130356494b5800758214451ac5f56fd4551d760571b4591e660972340e1355be4b347b66940a1255ba4a447732b7356f641e1665ce4e848b34d74971c4201705d04f048d35174b72003d55c2cb55e70e2ef41a1585ca4da4873467457143365f32c3750185,
0x16e51f16313366931ef62e1ed62d1eb62c1e962b3008611f578500094a0743380711f21bb8878773345f21f06e51f38851ef62e1ed62d1eb62c1e962b3008611ba83294b5801f578500022b0740ab3380dc06f8862a642317b6e047f5d34f94581e548e83f6087250e06e40db88400022b0ab0dc06f3011f388510a40424d5b548d6c241347031543a18472e6e95ea6e83707b600022b0ab06f3011f30db88400514b02e14903314703514d02652839452c3a052e3a45203870086a13eb0f83e90f03e50e13dd0c73ed10059b47859947159546258d44959d48006e0020714825306a66de29f6dc2976d828a6d02776e02a714f5590075583008618df5731ba88242017041e16641a15841214142217a1f26e51f18791e916a1ed1211ef1321eb1305d24f85d04f05ce4e85ca4da5c24bf5ba4a45be4b348f3594591e648d3514571df48b34d4551d74873464511ca47f33a4491b647732b47b66974d72460972374b72060771f74971c60571b74571460171373d7045f97037356f607356294b5800758210aa8731f57853707b60000a622b3380dd8830071b90df1b70b81b50a859546358943d58542e07000206f8810735621bf56394b58044119f5f16f54451ac5f56fd4511ca6017131b387a0aa8730758211bd80c0000a622b0dd1f31ba88269f2c96232c759718281817f81903a00141113e40d12d0396bc5c14bb5bd,
0x14461b15f66ff40510a5b548d47031572e6e94071145b749547231c7306ed03800103b7aa4191545c94d448434274270f41714e5c74cd48233f74070b4151485c54c648033c73e70741d1615cd4e248834874671718568318755d03d55c91557903f5ff14f5598df5743707b600022b0ab0711f30db2ff0091461b988b0071b90921b70911b50901b308f1bd80c0001be1ba57f88a87458a44757e4176cf2746c324d0001be0711ba43b4474044103018897651830691810571858355593e75513d003e76441c29041828541427c41027440c26440424d42129f30068940878d2ff24b6da46c6d645e6d24526ce4476ca4386c64286c24175970e35930d658f0c958b0be5870af5830a057f08f1b20072f76881b90f61b70f51b50f42fd29b2fb29a2f929959b4796df47a4571df60771e74a35148c4f05d116e68d7633eb6a92cb55e00200014d6cf91556d0057a700735d3e715f0095fe8df5773e31523db13c3d311b3cf1085cd4e21f07f85c94d45c14bb5b949c5b548d4883484521d048434244e1c448033c44a1ba47c3394461b14421a347432043e19347231c47031543a18474671760271674270f5fe70e73e7075fa70673a7005f66ff5f26f87326f15ee6f07306ed72e6e95ea6e80da6e40e18331bb8871bf56330356407000206f8860dd8830aa87307356294b5800758211bd80c3707b60000a622b3381f2888,
0x103800103b7aa4191545c94d448434274270f41714e5c74cd48233f74070b4151485c54c648033c73e70741d1615cd4e248834874671718568318755d03d55c91557903f5ff14f5598df5743707b600022b0ab0711f30db2ff0091b388d7fc2c92402c123e2c37503eb3a56923c36a840517d6b352e03640a1254201701480055ba4a45d04f014d02914b01e47732b48d74d52338a51b3797356f46061df3de27b3d62625f019f4564796d24526ca43844042e59a0f458f0ca5870b05840a81b40071b988b1470145153663d02526c442058167e36b73f2cb55e43c18c5ec6ec4421a35f26f844a1ba5fa70640510a5b548d47031572e6e94071145b749547231c7306ed03800103b7aa4191545c94d448434274270f41714e5c74cd48233f74070b4151485c54c648033c73e70741d1615cd4e248834874671718568318755d03d55c91557903f5ff0087723ce24b6c241757f88a1bf56394b58043a1845ea6e814f5598df5743707b61bd80c00022b0ab0711f31ba0db2ff1b61b288c0061836122c600b17f07e1810752c52322c92402c123e2c37505623fd55e3ef6a23f06a840517d6b341e16641a1583eb3a54201705ce4e85ca4da2905e152e0385d04f048b34d48734614c6a848d74d74971a74571251f3866061df6041d76001ca3da2724564794544724504636ce44759a0f65980ee5940df58b0c136b73f2cb55e,
0x18963203707b600073347489531d3707b600047373089431c3707b60007314728933163707b600072e4718923153707b600072f4708916e51f57850001f21ea1ee1ec1e81f08900071bd80c0001be1b61ba1b21b41b888f60e2c400b2c72211800062c92402c123e2c37503eb3a56963d217f8196a840517d6b328e5e052e03740e13542017014a0055be4b35d04f014d02947b69514901948d74d52338a7396fc51736d1470146061df3de27b5f41ac3d27895153664564796d245244443d1b50a13d025218362159a0f558f0cb5880b85830a26c44201b688c58167e1b388d00877214f5593ce24b8df5742fe6892fd24a2fb2492f92482f72476c241757f88a30188903800103b7aa41d16141915441714e41514841113e40911d40711440510a5cd4e25c94d45c74cd5c54c65c14bb5b949c5b74955b548d48834848434248233f48033c44a1ba47c3394461b147432043e19347231c43c18c47031543a18474671774270f74070b73e7075fa70673a7005f66ff7326f15ee6f07306ed5ec6ec72e6e95ea6e80da6e40e183336b73f1bf56394b58003d55c18755d2cb55e18568303f5ff9155791bd80c3707b600022b0740ab0dc0711f31ba88e16641f7ab40a1255ce4e83d53755ba4a448b34d5187c347732b74971a52b39b7356f46041d73e628e5f019f4544726da46c44042e5980eb5970e35840a74521d0602716,
0x18c062e1f578500033894a1bb1ef8bf62d1f578500033894a1bb1ed8be62c1f578500033894a1bb1eb8bd62b1f578500033894a1bb1e98bc6271bd80c0001b99143001858bb6261bd80c0001b79143001858ba6251bd80c0001b59143001858b96241bd80c0001b39143001858b86211bd80c0003009141b71838b76201bd80c0003009141b51838b661f1bd80c0003009141b31838b561e1bd80c0002c99141813002fb1b78b461d1bd80c0003009141b51818b361c1bd80c0003009141b31818b261a1bd80c0002c991417f3002f91b58b16191bd80c00030091403b1b517f2c52fb8b06181bd80c0003009141b317f8af6131bd80c0003009142c917d1b32f78ae5dd1f578500094a22a36e3388ad7483707b60000e022d8ac3593707b600074c48f8ab3583707b600048e74d8aa3513707b600074a48d8a934d3707b600074848b8a83493707b60004897468a73483707b60007474888a63463707b60007444878a53433707b60004857428a43423707b60007434848a33403707b60004837408a233f3707b60007414828a133d3707b600048173e8a033c3707b600073f48089f33a3707b600073c47f89e3393707b600073b47c89d3373707b600047b73889c3363707b600047a73989b32e3707b600047973689a32d3707b600073747889932b3707b600073447789832a3707b60004767358973213707b6000475732,
0x13391bb3010711f38d330a42317b71630d5d34f94581e548e83f6087253365f300022b0ab3391f30e18d21095b448c40524e4718926c341672f31343b18536e5f95eb6eb0e06e40db8d03008611ba88e1f288807000206f8860dd88307356294b5800758210aa8730000a622b3388d16a814d02914701452338a51f3865153660087723de0cd3da0c23d009c3ce09358e45258a44758042057e4176d327c6cf2746c52546c324d41514841113e40711440510a5c54c65c14bb5b74955b548d48089f44a1ba47c89d4461b147289343c18c47089143a18473e7075fa70673a7005f66ff7306ed5ec6ec72e6e95ea6e814f5598df57300022b0ab0711f31bb3010db8d07a81bd80c0004400e007522b1f25ba8cf7a21bd80c0001be3d01b25818ce7a11bd80c0001be22b06f0db1b23ce8cd79e1bd80c0004400714543d58cc79c1bd80c0004400754541b21ba8cb7963707b60000a60ab1f01f20e05ba8ca7523707b600036422a0dc36236836c3664040ab8c96de1f57850004754734711f21ec0a64811f08c86da1f57850000ab1f232e1ee1ec1f032c8c76c81f57850001f21ea1e81f05ce8c66be1bd80c00006f1be1b24414453d88c56b51bd80c0001be1b21b63d85898c468b1bd80c0001be43d06f4533e68c367e1bd80c0001be1ba1b25818c266c1bd80c0009143001b554e8c16651f57850004721f23e70a7474488,
0x16f536f3295f019f4402c96fe8da7358974774a51ed1215ba8d90aa8733388d114f5598df57306e0020718d807356294b5800758210000a622b1bb1f28db2c63d41233345f21f08c732f2c232d2c11ed1211ef1220000ab1f25bb6fe8da80e3cf7724708910095fe72e6e91f08ca0da6e40e15f936f3280dd6f64412ca0a549d7348986ff8d74764a40aa8733388d10000a622b14e1f25ba8d980e3cf7724708910095fe72e6e91f08ca0da6e40e15f936f3284412ca6ff8d70a549d7348984764a45bb8d60dd8d41f38d30aa8733388d130086107582194b58014f5598df5730000a622b1bb0718d82c53d51243345f21f08901ef5f11ed5f03332c43312c31e911f1eb1200000ab1f25ba6ff8d714c3e02e53345f25c74cd70a2e91f08c84828a144c1bf48089f47489547289347089174070b5fc70a73e7077326f17306ed72e6e90da6e40e15f936f3294408d57358974774a51ed1210dd8d41f38d330086107582194b5803388d10aa8730000a622b1bb0715bb8d68c71f112332f2c232d2c13d50ac6ff2c958542e1ed1211ef1220000ab3391bb0711f25bb4408d58c71f11231ed12132f2c232d2c11ef1323d58cc5ba4a46ff2c95be4b34551d747789844119f47b66960571b7356f65f16f500022b0ab3390711f20dd8d412540b2615ba4a46c942f47789844119f7356f65f16f50dc6e40e18d20db8d000022b0ab,
0x103e7710036e214d6cf14f5590075583cf86f3e41563d81330095fe8df5771f08901e916a1ed12118755d1ef1321eb1305d24f85d04f05ca4da5ba4a44211dd41f1d541b1c84131b54231e491557e5be4b348f8ab48d8a94878a54778982287900e16f747b66974d72460972374b72060771f60571b7457146017135f97037356f65f16f500022a1f20ab0dd8e17015f71af73b89d4113df47d4bb5540645c013c18477f0393ab4043b054976918755d0e16f75f16f503e7713cf86f5d24f848f8ab74d7244131b55f97034231e460972341b1c860171341f1d560571b4211dd60771f91557e0000ab0dd2291f13db8e08da5ba4a46ff2c947789844119f7356f65f16f50dc8de1f38dd3388d10aa8730000a622b8df80e0095fe3cf1081f07f80a54865b548d4888a648089f47489547289347089174671773e7077326f17306ed72e6e90da6e40e183307000206f83207356294b5800758210aa8733388d11bb8dc1f38dd0000a622b0dc8de00206f83207188e0dd88207356294b5800758210aa8731bb8dc0000a622b1f38dd12540b2c85ba4a46ff2c947789844119f7356f65f16f50dc8853365f31f28db06e0020718d830086107356294b5800758210aa8733388d10000a622b1bb8dc1083ce0931f08c85b548d57e41248089f47489547289347089143a18473e7077326f17306ed72e6e95ea6e80da6e40e15f90dd,
0x118281817d6b303b7aa17f81918568318755d03d55c4201dc41d1cf4191c34171be4151b94111b040e1a940d1a240a19c40718b03f60291557e5ed6ef5f06f75f36fb5f46fe5f77025fb7095fd70d5ff7116037196067210000e12298e81832286e640431222d6042255f72235f636c7c62215f521f5f45eb6eb0e08e636931136731036530f36330e72e89247048c5b57f41f18e50dd8e122b8df0000a61f20ab8e78c848089f4748954728931ed12173e7077326f17306ed5ba8ca0da6e447048c5b57f41f18e50dd8e122b8df0000a61f20ab0e08e67d24057640e165b03f8e42288e374d8aa36931136731048f4f972e8925d217947048c3ec6a168d7635b51072cb55e5306a63cf77291556d14f5590075580095fe8df57700022a0ab0dc1f18e577f1858e20e16020393ab4043b054976918755d91556d2288e336931136731072e89247048c5b51073cf77248f4f95d21793ec6a15306a614f5590095fe0075588df57700022a0ab0dc1f103f8e474b2255f72235f60e079100022a48e3663682288e34f05d116e48d8a93eb08874b71e56540b6061dd4208354181c24101af4081925fe70e5f66ff5ee6f041c7b50da6e40e16020095fe91556d8df57700022a0ab0dc1f103f1852298e28937306ee5ed18a4073b947349554a0485b61123d03615140141466a851f3833db8e018477f0393ab4043b0004000549769,
0x14041824211dd41f1d541b1c840f1aa5ea6ea60771f60571b6017135f56fd91557e0dc6e42287910e18e90db6e972f8914717f222b8df0a46e30ab8e70000a61f21f08ed58628c00a14800528b1ed14701429120528f20414b03165936251536166f39852b3973d10483e766154b3b941c1ce40618a6027185ec6ee7478a67318934894db47348e5cd15b5b710e3ec08d5664104231e460972314f55929355a14d6cf0040000036e23e407755e3f341b1c86017133d805e5523d703e75741f1d560571b4211dd60771f40f1aa5f56fd00969091557e0075588df5710000a52290dd4051851eb8ec6a814701451f3835153613db0643d10485553df54b3b94101af40618a5f67015ec6ee73b89d73189347d4b547348e5c113a5b711014f55914d6cf0040000036e23e407755e3f341b1c86017133d805e5523d740f1aa5f56fd00969091557e0075588df5710000a52290dd03f1851ef8eb83541c1ce4181c24101af4081926027185fe7105f67015ee6f27478a67438a373b89d7338954894db4854ce47d4b54754965cd15a5c914f5c11395b91174211dd60771f00969091557e0000a52290dd1851e98ea8901e916a1ef1321eb1305d04ea1ed6ca5be4ad4761a048c1e04791a547a6c522c6e62298e822519922319822118f21f1876067215f36fb5f06f75ef6f35ed6ef00022a1f20a51f04700e18e93c254f052038001,
0x11b30f31b50b71b90aa1b70a958142259a47c5884405844320001be3d145644044443d0758f188f1bb0e81b30f31b50b71b90aa1b70a959746e59a47c5884405844320748ef4522f87104dc4888a67467186031ce41d6613e639866e20428e00a2911f966037e28d58651d0201480050718cc4452d44412ca4573044552fc3386e73372d77044b647c89d73a7015f71af4113df5540643da38351e6a828b1ed14701465936251536129355a1bf56394b56e3ec08d5664104231e460972314d6cf4043b05497693cf77214f55914b8ee0040000036e23e407755e3f341b1c86017133d805e0075583d405300969018400617f05b5523d740f1aa5f56fd18105118305254e3c940b19d5f16f517d08356440a4211dd60771f18755d91556d0000a58de32c32e3303323340dd22903f7146fe7027123d08f04686db29006e00230086007356294b56e00091418507041c4530748ef1f565c37229066828d58851901c0008de0083d500514b8ee66814a0052911ff14901928d1f114701466738851736865b3695153613df06b3d304e3d10485593e754d3c154b3b94141b840819240618a5fa7085ee6f25ec6ee73f89f7338957318934814c047549647348e5c51435b91195b710f1ec8901eb8ec1ef8eb1e98ea0040000036e214d6cf14f5590075583e40773d805e0096908df57118477f0393ab55e3f35523d75493b103e757,
0x189f4153e24814c069d22c5c51453df38a52202914c6a81470145153663d08f651f3863da8f52c87d56ab40c03800103b40d0087725667733ce77118568303f8f24231e44211dd41f1d541b1c84131b522879060972360771f60571b6017135f97035f16f514f55903d55c18755d2cb55e91556d8df57700022a0aa0a51f10dd8f76ee5ed18a7318934073b347348e68f2145b71110000a51f10dd2290392c93d08f67015f71af73b89d4113d947d4b56992285c113b0000a51f10dd2290392c93da8f50051475df14b01c14d02214902028b65a51837451c3803eb0f83d50ac3d90bb1ba88f1b70b81bf56394b56e91556d00877214f5591b30a71b50a81b90f60008de3cf00458459a5888f48611ba88a30124d57e4126c24131bf56300094a40443b07406f8f341c6c525406e0023008600758f10718cc43c2b84452d44412ca4573044552fc3386e73372b66fa48f4728937306ee5ed18a4073b954a0483d08f07134e57036946ff49f7154ec5ce1655be1345ba1245d016f3e80813d805e3d40533ea08718400617d08317f05b18305218105156440a5624025523d754e3c932d72632f72733172833372933572a18755d0735621bf56394b56e91556d8df57747b66940b19d5f16f54778987356f640f1aa5f56fd41f1d560571b48b8a874971c4211dd60771f48d8a974b7200000aa0a51f10dd22903f8f288f1bb09d,
0x140f3d833730a55906a54e05456408855205f42383c1846d503e00103b8fa2c123e2c52322c32206a82416a22356962232c779a03d55c18755d0735621bf56394b56e91556d14d6cf3ec6a15306a614f55945830c14b8ee2911ff6673880040000036e20075588df5770001f20a51f100822836c47247447847c7173394574413d94453e53eb3d53de0382c98fb87c1bb09d1b30f31b50b758141d59a47658843a58442b06e00207141f6c425530066643d2b93372b74063b66fb49068e2155b61123d03615140141468f90756a740e3d50735621bf56394b56e91556d3ec6a15306a614f5590075588df5770001f20a51f100822836c47247447847c33945945744144500514a2902c969703b8fa87c1b30f31b50b71bb0b459a47658843a58442b58743506e0026ca2654432ce07142740c3ce7014a86c625a69421f5bc12b43f2c03006663d63774083be6fd4983372d865e1f66902185b811b4103dc7054b728e00a3d23686982295c013c28d58628b5855160193da38314800551e6a814f55929355a0735621bf56394b56e91556d14d6cf8df5770001f20a51f100822836c47447847c33945744144500514a2902c903b0741468f91453df38a5c44c052202948089f14c84173e7070da6e40e165b2288e336935336735274d8aa48f4f25d31783ed3aa5306a614f5598df57700022a0a51f10dc0098f87085fb1b873f,
0x115f43e4275cd4dd6c625a7102f94083bd45246b54c04a6da29117e00641c3f91815936a42362c400b2c37502c722e18306f17d0432c121269f3e955b3e854b3b568f3b641728240725518755d2cb55e18568391556d8df5770000a51f14744883390052c803e03b0716c46d43018fe00a28f60728d6052c05e217c00618304618104517f04454a3b84072556c541f43d2b96fb4905b61123d036128b5845140141468fc0700020756672ff2a506f47f2fd2a32fb2a22f92a12f72a06e12a630066633730a4234115667731855e629355a18755d0735621bf56394b56e91556d3ec6a15306a614f5590075588df57745830c0001f20a51f100822836c47247447c48871733900514a2902c803f8fd3fb56184c41d29118104b6db46b54c3c01830634532f940925a5543de7114dd6c74274112755cc15f43f2c06cf4463e63986fd4984472da66e2045b811b7054b728e00a3d23685c013c28d58628b5855160193da38314800551e6a814f55929355a18755d91556d14d6cf8df5770000a51f100847447c48833900514a29003f1843010711468fc2da4464457054b758a0c35c013c3da38351e6a81470145153613d11125b74906fa2b943c7581ba87c1b30f31b50b759a47b58843f58443007000207566706f47f2fd2a32ff27b2fb27a2f92792f72786df29e6cd26c6c92606e12a66d227d3006664143e640b3ca42140b,
0x194b56e91556d14d6cf3ec6a15306a614f5590075584442d314b8ee8df5770001f20a51f100822836c4724744784824883397037154594574413d50052902c803e03b5159032c06fd49843e83d5b811b3d236965a1f128c00a28f1f665f3773d70b45874354439016ca26540c3ce69421d2c400b2c722e2c37502c121269f3e917d6b368f3b64172824072556d54556c541d5900d458009d1ba88f42029e1b30f340e26c1b50b740a2601b90aa1b70a96de47759a4766cc43b58843a6c842c58442b29355a03d55c2cb55e1bf56394b56e18568391556d8df5770000a51f114c4744783394574414450052902c803e03b3d128a3e143c44c30106f90212b3d60b35bd4a85864347002ce0000a51f147833906f1bb44390188f1b30f31b50b71b90aa1b70a959a47658843a58442b1bb86106e0020756a740e2d13366660735621bf56394b56e0001f29143ed22836c7034594574414450703009008b02c400b17e0062fa00c2c722e2c12122c37501838b61818b32f959f69f3e968f3b617d6b31b488f4172e74072b74203011b784b3366663018fe2fd27f1b90d22ff2532f72500754211bb09d1b30986d54575914566c541f58141e03d55c18755d2cb55e1bf56330356494b56e18568391556d8df57743d2b944d2e90001f20a51f122836c4744883397150052c803e03b3d16fa70a0718ff11b5b94983d27a76fc2c03e7,
0x114a0742900390712c83d09092302c600b6a13eb2c560c55c0712cb55e91556d0008de0391842c814928f2c24182c017f90869f2c759700091403e2c82c21839076bf18307217f0615536b055d3ec5553db6993dc41d2914192864112753006892fd2832ff2732fb2702f926f6db46b6d745d6cf4460709054532f97114dd5cc15f44f2ec43f2c03e639870d4d06fd4984472da66e2043d13635c81525b811b7054b728e00a65979b3e238f3d23685c013c28d58628b58552602c5160193da38314800551e6a814701451590303a00118568303f8fd2c98fb29355a03d55c18755d94b56e91556d14d6cf3ec6a15306a614f55945830c4442d314b8ee2911ff6673880040000036e20075588df5770001f20a51f100822836c47247447847c4824844887173397037154574413d93e53eb3d50743de03890641b43c83d5818ce1ba88f42029e1b30f340e26c1b50b740a2601b90aa1b70a96de47759a4766cc43b58843a6c842c58442b06e0023009000735621bf56394b56e0001f291414c3ed22836c70345945744144500507403e3d33d043e07090588f1b90df1b70b81bb0ac1b50a81b30a75954665894415854330001be4414454513d50759048c21bb0ac1b30a758042158543307400206f9023009000718ff44d2e970b4c95c614c43d2b93e038b6fb49028b58452402a5b61121460053d03611490150735621bf563,
0x100847847c4823390052900711b41b21ba14790e00a28f60828d60628b58414600514960b17c7502c27fc2c190b1830526923c354e3c240a90c6c843058587c1bb09d1b309858141e43d2b96fb4905b61123d090929355a2cb55e1bf56394b56e14d6cf18568303f3b04053ab5497693cf77214f55918755d91556d8df5770001f20a51f100822836c47247c4844883396ff45744100514a0742900390711b42c890d6663012603372c70001f291422836c6ff6c940a90c6bf5536bd17f58f18755d18568300091403e1822c190b58428a00a1466a828f1fb28d1f151f38366338465b3693db13c3d311b5c14b75b94987042da6fc2c044644543e42658a0bf5820a114f55929355a14d6cf8df5770000a51f100847447c3390052900711b590a2372c600b6a53f72c559356007a18000617f9081839072c123e6a840542029e6de47b59b0f341d2914192866db46b1b288f30000c4532f91b90d92fd2832f76887114dd59345c6d745d1bb0c31b70c01b50bf2ff2732fb2702f926f5cc15f44f2ec58b4456cf4463e639870d4d04472da66e2045c81527054b72c375028e00a3e238f5c013c17d60b28d58652602c3da38314800551e6a828b1ed14701465936251536129355a2cb55e1bf56330356494b56e14d6cf18568303f3b04053ab5497693cf77214f55918755d91556d8df5770000a51f100847c484488339457005,
0x118568303f3b04053ab5497693cf77214f55918755d91556d8df5770001f20a51f100822836c47247447847c4824844883396ff4574413d500507429003907191287c1bb09d1b309858141e43d2b96fb4905b61121bf56394b56e91556d8df5770000a51f14723390711b45853d191106117e81817d6b35553da42029e40d2654112756de47b6cb43730068959b0f34432ce2fd2831b287c7014a86d745d1bb0c32ff2732fb2702f926f5bc12b4073b344f2ec58b4456cf4463d637768f21470d4d04472da65e1f63d13635c81527054b728e00a65979b3e238f6982295c013c28d58628b58552602c5150153da38314800551e6a829355a03d55c1bf56394b56e14d6cf03f3b04053ab5497693cf77214f55918755d91556d8df57718305254e3c20000a51f100847847c48433945700514a0742900390711b42c958540b1469100d91b888f59345c1b70c044f2ec58b44570d4d04472da5c81527054b73e238f5c013c52602c3da38314800551e6a814790e1bb0ac1b30a714f5591bf56394b56e91556d14d6cf14b8ee8df5770000a51f100847847c4824843393d50052900711b458490f00a28d1fa28f1f666338465f3773db13c3d712b5c14b75bd4a87042da7002ce44644544243658a0c05860b11b688f1b90d259145644d2e970b4c95c614c3e038b28b58452402a29355a1bf56394b56e91556d8df5770000a51f1,
0x18e86067216037196007155ff7115fd70d5fb7095f77025f36fb5f06f75ef6f35ed6ef0e06e40db6e972f8914714865b51073ec6a13cf77214d6cf0098f80dd8f71bf56394b56e5306a691556d29355a14f5590075588df5771f08ed0a46e30ab8e722b8df0000a61f291682618282517f82403f41141d2915667736db82718583c1ba87c4222a642029e1b30f340e26c1b50b740a90c6e047f6de47759a4766cc43b58843a6c842c58442b06e00230090003d55c18755d0735621bf56394b56e0001f291400814c3ed22836c7036ff4594574413d944545100507444a3e71484523d243c07091500514902814702700014e14c14a52391400617d08317f05b1830521810515644045523d154e3c242029e40e26c40a90c6de4776cc43b6c842c06e00230090007191218568303f3b04053ab0389062911ff66738807356294b56e3ec6a15306a65497693cf77214f55918755d91556d45830c4442d30040000036e20075588df5770001f20a51f100822836c47247447847c4824844887173397037156ff4574413d93e53eb3d50743de91307218200655d3eb1810624192865553da6d745d41127544f2ec6cf44670d4d04472da6a02315c81527054b717f05017d04f3006663e238f6982295c013c54f3c43372c752602c3da38340b91014800551e6a81470145153613d191158490f69221c2c890d1b590a14d6cf14b8ee,
0x15c14b770c2ec7042da44e45c4464455920d758a0bf03d55c18755d2cb55e1856839155790001f300529228a0a507133940f47c48403e40b4211b591a00a29120128f1fb28d1fa66b3906633843e32313db22900000529228a6986a02c99190521826c054e3c200018618440b42117e0399181525c94d03e239070c2ec66a20144e45c29090a5920d71b488f1b784b2fd27f1b90d22ff2531b30986d54575914566c541f58141e1bb86144d2e943d2b93016b770b4c96fb4904061135c614c5b61121bf56394b56e9155793d03615140143e038b52402a0001f30080051470a507133947247447c4824840741f191788f1b70e51b50d71b30d01bb0ce1b90cc59746a59345c59145658f45007091543d2b96fb4905b61123d336a3d03614532f944f2ec44d2e95170185140147114dd70d4d070b4c91460055cc15f5c81525c614c1490203e63983e23903e038c51c37e66e20566a2016682006611f965b1f229000a28f1fe28d1fd28b1fc66638952391444b2e47094c25c41463de91307590414b8ee0040000036e23d41233ea16e3e41564502f04442d33d81334406c24566c145830c6fe49e5ba49d5d04ea7144eb5ca4d570e4d67024ae5be4ad3388ad7164f34891d24761a048c1e04851c64831c14811bc47d1b34791a547519547318e4861cb47a6c536f74736d74648e74b22c6e622519922319822118f21f187229,
0x11f19170756a742017040a12518568345830c5d04ea5ba49d03f69e7164f348c1e04891d24861cb4851c64831c14811bc47d1b34796c44761a047519547318e4442d340e1354566c148e74b6067216037196007155ff7115fd70d5fb7095f77025f36fb5f06f75ef6f35ed6ef7024ae5be4ad3388ad2295f84717c60ab7512255f72235f62215f521f5f40e08ac47a6c536f74736d74636b74536974436774336574236374122b8df03d55c18755d1bf56394b56e9155791f291629355a3ec6a15306a614f55900755828b5843d03615140143e038b52402a0000a60080058de1470a507122d91e8af17e6b41838b59155790001f30a533945747248803e40b4210743001b391d84b1b688f2ff2802fd27f1b90d21b30d06d545759145644d2e91bb86170b4c93016b75c614e4063b64163e968e21569e22f2c891b1810622c32255553db6993dc03a00103991817f81903d55c18755d1bf56394b56e1856839155790001f38de3d13e10a507136a33940f47247848203e40b4210741f01b441091c2b943c41f6fb4906c42535b61142fe7494066b31bb86117c0063016bb18390733572f03d55c18755d94b56e1856839155790001f38de3d10a507136a33947247803e40b4210741f017e2c21802c891b00b2c72302c52262c32252c99192c190b18307255d3ec6a13ed6993dc03a00103991817f81941915441113e5c94d0,
0x13d837c51c01f3e038b52402a0000a60080053d514c8de1470a59252e944c45570b4c96d42825c614e0001f30a548233906f3015914179242c043e83d6fd49843d41c3d28275b811d6c52544532f94083bd4073b77114dd54c04a54b0446da2915cc16117e00641c3f91815936a423668f2132c400b2c375018306f17d06c2c922f2c722e2c122d55b3e869f3e918755d2cb55e0735623d837c51c01f3e038b52402a30086194b56e9155790001f300800514c1470a547448833940b45142140f07418403e06f1bb03b41692389172e6ea4716d95eb1820dc7d24059213377300ab4b347b4ad5bf13540f92022879122b8df1f29160000a654868c3d13d93e10a50e09226ee7318930dc6e447348e0db70a5b71135ed18a5fd1bd4073b94173ea54a04855a07018477f03e7640393ab9155790001f354868c3d13e10a50e022940592105f5533d818477f03e7640393ab4047d20dd6fd5f41aa9155791f291622879122b8df0000a654868c3d90e040f9206e622519922319822118f21f1872298e85f06f75ef6f35ed6ef00022a22c0e191f05b17e9185523d103800103b7aa41d16141915441714e4151485cd4dd5c94d05c74c95c54c27102f970c2ec70a2e97082e445246a44e45c44c45644a4505960e65920d95900d258e0cc1b888f1b391d1bb8611b70c030127558b4456cf4464472da7054b75c013e41091c1b591a,
0x183d43d41b3008615818ce1ba87c1b30f31b50b759a47658843a58442b1bf56394b56e9155790001f30050a533914c3d33d003e47445744140b42140f44507406f92a6ea5eb1820dc7d222879100022a40472e0e09294f848f8ab5d317a74d7244237d70dc8c90e175136d31236931136731036530f36330e72e89247048c5b510940576403f5ff22b8df9155791f29160000a668c0ab92835c6571ec5130133ce35d29255714e5560065550000058df9274b35bf13547b66940f9200dc8c90e175136d31236931136731036530f36330e72e89247048c5b510940576403f5ff0aa6e30a59253d837c51c01f68d7635497691460053cf77214b8ee14f55922b8df18755d2cb55e9155791f29160000a60080053d514c1488de92605b17e9185523d103800103b9234179245900d43008611ba87c1b30f31b50b759a47658843a58442b06e00203f69e18583c0759044442d340e13542217a4201704563034502f04402c940a1257024ae5be4ad3388ad5d24f25d04ea7144eb70e4d66fe49e5ba49d0ab60407191e47a6c536f74748e1e748c1e04891d24861cb4831c14761a047519547318e47118622c91f6087256067216037196007155fd70d5f06f75ef6f35ed6ef5eb6eb0e092222b8df03d55c0735621bf56394b56e3ec6a15306a600755854976918755d68d7633cf77214f5592cb55e9155791f29163d0361514014,
0x11f29163d23685160193da38351e0243d136365979b28b58529355a8df9275150150000a600568c3d514c1493e73d703e93100a29120528f20400029228a28c66e9300e61b888f59746a1b70b14532f95874367114dd4432ce5cc1617014a841c3f81bb8615bc12d56007a3016bb40c8181800061b36b418755d1bf56394b56e1856839155790001f30a533903e47247848845740b4210740711b403b17c18217e92f3dc41113e6982295c14b72c860b7042da17c0064464451838b758a0c01b688f1bb8613012821b90d21b30d06d545759145644d2e970b4c95c614e4163e818106e17f06d18755d1bf56394b56e9155790001f38de0a53391493db18447c4820740711b403b55b92e26f2f86896cf4462ff2634472da2fd25d2fb25c6cb4377054b76c84304432ce5c013e58587c7014a84103db1bb8615bc12d5540623016bb40c8181800061b36b417f92c18306f17d06c1bf56394b56e03a00103992b18568318755d03d55c9155790001f30a533903e47247847c48845744140b42140f0740711b43d73e755a92d6892f926f2ff28f2fd28d2fb28c3018286cf4466db46b4472da4532f97054b77114dd5c013e5cc16141081941c82403d55c94b56e9155790001f30a533903e47247847c48840b42140f0740713e718217f92c05b17e9185523d100018618440b42140f03992b11d4082595b94986c64246fc2c043e,
0x10000a63ce3e73d803f9367b541d3fc0dd6fd56007c5f41aa18477f22879100022a3e703f03840f0e093577f2287910e191f22d6c518505e47b4ad5523d75bf13522b8df1f29160000a60a53d803f03840e9348957326f24754960dc7b55b911c5ef19241d3fc4093c156007c54c04e18477f2287910e191f22d6c547b4ad5bf13540f9320393ab4043b003e9313d837d3d63776601f865e1f622b8df54976918755d0a46e30ab92868d7632cb55e9155791f29163d23685160190000a60053ce3d514c1493e728f9332d37024ae44569e47118647a6c548e1e74891d24861cb4831c14761a047519547318e22c91f6087256037196007155fd70d5f06f75ef6f35ed6ef5eb6eb0e092022b8df54976918755d0a46e33388710ab92868d7632cb55e91557933172d32f72c32d72b1f29160000a63ce3d903f40f93292e55a92d1b591a07000203a00106f92a03992b0759044442d340e1354201704502f040a1257024ae5be4ad5d04ea70e4d65ba49d47a6c54406c24566c148c1e04891d24861cb4851c64831c147d1b34791a54761a022519922319847519522118f47318e21f18722c91f2298e86067216037196007155ff7115fd70d5f77025f36fb5f06f75ef6f35ed6ef0e092972f8914716d940576418568322b8df03d55c18755d0735621bf56394b56e9155790a46e33377303388710ab92833172d32f72c32d72b,
0x18df03d55c0735621bf56394b56e91557929355a0a46e33377303388710ab92833172d32f72c32d72b1f291628b1f365d3713e639752a7c351937014f5598df9270000a60053ed68c3d414b03e93a88f1b30f31b50b71bb0ab1b90aa1b70a959a47658843a58442b0001be3d445744144506f93960d17c0062c923918307b18107a6a53f95613f817f82418755d1856830009148de14b3e703e40f03b41c9386ba4442d31f113340e13545830c42017041e16640a1257024ae5be4ad7164f35d04ea5ce4e35ba49d47a6c536b7454406c248e1e74566c148c1e048a1d84891d24851c64831c147d1b34791a54761a022519922319847519522118f47318e21f18722c91f2298e860872560672160471d6037195ff7115fd70d5f77025f36fb5f06f75ef6f35ed6ef0e092972f8914716d940576403f9363d937e6611f929000a28f9333e639866e93028d58628b58551d02014892622b8df29355a0a46e33377303388710ab92868d7633cf77214f5598df9272cb55e91557933172d32f72c32d72b1f29160000a60080053d514c9372d37024ae44569e47118647a6c548e1e74891d24861cb4831c14761a047519547318e22c91f6087256037196007155fd70d5f06f75ef6f35ed6ef5eb6eb0e093540e9340393ab4043b022b8df54976918755d0a46e33388710ab92868d7632cb55e91557933172d32f72c32d72b1f2916,
0x122993f87c1bb0ab1b50a158342a5844321b36d407400207193c06f8c34412ca4522f843e2bf43c2b843a2af6ff49f7104dc6fc4976fa48f6f84874778984888a64748954728934708917356f47467177326f17306ed72e6e90da6e43e707c0dd6f55613fc5f019d41c7b85ba12640a3c954f05318477f0393ab4043b022b8df0735621bf56394b56e9155791f29160e18e80000a60a53d454833922903f93e88f1bb0bb1b70b80001be1b21b81b43d958893d8603012610754326c942f58542e94b56e00091418540b44007193c7b841d3fc40a3c956007c54f05318477f2287910e191f22d6c547b4ad5bf1350393ab40f9324043b003e93a3d837c51c0213e639714a00552a7c314901b14701a5193703d593714d6cf0a46e30ab92868d7635497693ec6a13cf7725306a614f5590075588df92722b8df18755d2cb55e9155791f29160000a600800593b88f1b391d1bb0e81b90e61b70e530129159746a6db46b1b591a07000206f9394532f97114dd5cc16141c93803a0010756a70397ab4442d340e13545830c42017041e16640a1257024ae5be4ad7164f35d04ea5ce4e35ba49d47a6c54406c248e1e74566c148c1e048a1d84891d24851c647d1b34761a022519922319822118f47318e21f18722c91f2298e860872560672160471d6037195ff7115f77025f06f75ef6f35ed6ef0e092972f8914716d940576422b,
0x16ef5eb6eb5f07900e079122993f3388710ab92868d7635497693ec6a13cf7725306a614d6cf14f5590020008df55500737322b8df32d72b32f72c33172d03d55c18755d2cb55e0735621bf56394b56e9155791f291600593b0000a60080a53d494421b6923c72c869f2c759754f0520009143d440b03e03b2c21839436892f926f3018286cf4464472da7054b75c013e41081917e92f17d08318305256440954e3c76a924069321b2c87492ff25e2fd25d2fb25c6c843058587c33572f1bf56394b56e8df55500737303a00103992b18755d03d55c9155790001f30a53d433947247847c48845736a44140b1f042140f18407403e0713ea1b21b41ba9424096a92405650832c800b17c0062c190b1830722c72301810622c52262c321655d3ec6a13ed5553db6993dc17f8196913be41915441113e40911d5c94d05c14b75b949870c2ec7042da6fc2c044e45c44644543e4265920d758a0bf5820a103d55c18755d2cb55e9155790001f30a533947447c48442140f18403e07103b3ea1b59414b75c013e7042da41081944682817e6bb18306f55b3e841714e5c74c970a2e944c45630091d5900d003d55c9155790001f30a533947247847c48248845740b42140f07403e07103b1b394089172e9294716d940576403f93e0e18e822b8df9155793377303388710ab92833172d32f72c32d72b1f29160000a60a53d454868c,
0x15583e32313db2298df5722c800b2c72306a13ed4191545c94d070c2ec44e45c3ea9415920d71b488f1b79452fd27f1b90d26d545759145644d2e970b4c95c614e5b61144163e84066b355a06c1bb8615526bf17c0063016bb2c190b2cb55e0759041bf56394b56e17f8192c32252c52266993dc1810625553db03a00103992b18568318755d03d55c9155790001f30080040a53d503e33907147248840b44147447847c48248436a45141f42140f4451b24101829466e23d86b90020001f111114d6cf0075583e42883d12538df5746d84642fe84b5950de94b56e9155796c541f43d2b96fb4900001f30080040a503e33907147248840b44147447847c48248436a45141f42140f4450741b23005535b72fc1b79454b75c013e7042da41081944682817e6bb1839432c375017d6b34076b73008611ba9421b59411b39403eb3a252f03514600514b6682911f928d1f714902066037b51c37a03a00107000206f9393d86ba03f69e03992b0756a718583c4442d340e13545830c42217a42017041e1661f112340a1257024ae5be4ad7164f35d24f25d04ea5ce4e35ba49d4406c247118647a6c536b74548e1e74566c148c1e048a1d84891d24861cb4851c64831c147d1b34791a547519522118f47318e21f1874761a022519922319822c91f60872560672160471d6037196007155ff7115fd70d5f77025f36fb5ef6f35ed,
0x10db6e922b8df0735621bf56394b56e9155791f291600593b3d49440000a60080a503e33972e94b40d4231e403a0016097230393ab0dc6e440492922879122b8df03d55c5667735496e118568318755d9155791f29160db6e90000a603e72e0e094a1a022c91f5f06f700022a4760e19497aa41d16141915441714e4151485cd4dd5c94d05c74c95c54c27102f970c2ec70a2e97082e445246a44e45c44c45644a4505960e65920d95900d258e0cc1b888f1bb8611b70c01b50bf30127558b4456cf4464472da7054b75c013e4109471b394003a00103992b0759044442d340e13542017041e1664502f07024ae5be4ad5d04ea5ce4e370e4d647a6c536b7454566c148c1e048a1d84861cb4851c64831c14811bc47d1b34791a547519522118f22c91f2298e860672160471d6007155ff7115fd70d5fb7095f77025f36fb5ef6f30e06e44402c940a1250dd6f66fe49e5ba49d73489822b8df03d55c18755d1bf56394b56e00593b3d49441856839155791f29160000a60080a503e3390da07147221e4882222244779481f766037b28c7a90020000075583d82228df5726963d62c869f2c759755305d1829462c32256993dc03a00103992b18568318755d03d55c9155790001f30080040a53d503e33907147248840b44147447847c48248436a45141f42140f4451b241094739566f2033e66a928c7a900200014d6cf007,
0x19155791f29160000a60080a595186007544030126d58943d6cd43e07094f4452d44422cd43e2bf43a2af7036947004a76fc49743c7ac6f848747b6954788994748954728934708917396fc7366f97326f17306ed72e6e90da6e40dd6fd5f41aa2287910e194947749d5bb12540b3ca54e0541846d52c32166912175be1362c12123d336740e93468f2145170183d937b3d13601460056611f76591ee1496af14b01c28c7a965c36f51836e0020002c521914d6cf14f55900755869221c2c779a8df57222b8df94b56e00593b3388710ab92833172d32f72c32d72b3d49440393ab4043b054994e03e94d68d94c2cb55e18755d9155791f29160000a60080a52c99500b11b68c45874395884400747871b36d40735621bf56300094a3d83d243d43b43f44344407094f2112c85e63ce7691846e100018668c03f54994e89172e94b4716d94057643377303388710ab92868d94c2cb55e91557933172d32f72c32d72b1f29160000a60080a503e94d5598df57214e7722c87d03ce7630002ca00868d94c0000036e20075583e40e08df5733d88c51ba88f1b30f31b50b71b90aa1b70a959446059a47658843a58442b06e0020759044442d34502f00719487024ae70e4d64406c24566c147318e21f18747a6c54891d24861cb22519922319822118f47694922c91f2298e86067216037196007155f06f75ef6f35ed6ef0e094a,
0x14ad47a6c50a46e333887133172d32f72c32d72b1f29164891d26037194831c15fd70d4769494751955ef6f347318e5ed6ef47118622c91f22b8df5eb6eb0ab9540000a60e12c88de07107414d95701a5193751460053d425e14b60d6c843017c92f58587c1b50b758843f6cd26a2fe7491bb8613016bb18305d17f05b14d0221490205526a551c38033572f1bf56394b56e4406c236b7451f18f80dd6f545830c7164f314f5591b394003a00103992b18569000895218755d03d55c91557903f69e4442d37024ae48e1e76087254861cb6007154751954711865eb6eb40e1355be4ad47a6c54201705d04ea48c1e040a1255ba49d4769494566c16067212298e822118f5ef6f321f1872231982251995f06f74891d26037194831c15fd70d47d1b35f77024791a55f36fb47318e5ed6ef22c91f22b8df33887133172d32f72c32d72b0a46e30ab9541f29160000a60e12c88de0710743d895677051235e14f5593cf2118df57200000968c2c995560422c91f0e095322b8df0000a60ab9544f848f8ab5d317a74d7244237d70dc7d240510a5b548d47089172e94a22b8df03f5ff1f29160000a60ab0e09536e30a59510ab92868d94c2cb55e9155791f29160000a600895277f0e18e82288e336935336735274d8aa48f4f25d317a4234115667731855e62c99500393ab4043b054994e03e94d22b8df18755d68d94c2cb55e,
0x195b88f1bb0ff1b30f31b50b71b90aa1b70a959c47e59a47658843a58442b06e0020719580759590053a73ce35e3ed3aa5137705306a614f5590735621bf56394b56e9155790089524566c16067212231984406c22298e821f1875ed6ef22118f5ef6f32251995f06f74442d37024ae47a6c545830c7164f348e1e722c91f22b8df6087250a46e33388710ab95433172d32f72c32d72b1f29160000a60e12c88de95a8f458543358944159b47d0004574414458de3cf0040759599411b492f17f92c1839432c37503eb3a53e639a3d537517d60b52e03652b03051801b14800514d95714b02114701f51d3813d89564791a55f36fb47d1b35f77024851c65ff7114566c12298e822118f21f1872231982251995f06f703a00103992b4201705d04ea48c1e060672140a1255ba49d18569000895218755d03d55c91557903f69e4442d37024ae48e1e76087254861cb60071540e1355be4ad47a6c50a46e333887133172d32f72c32d72b1f29164891d26037194831c15fd70d4769494751955ef6f347318e5ed6ef47118622c91f22b8df5eb6eb0ab95414f5590000a60e12c88de07107495891b2c37503d036518161117f61017d60f5150171856909155794791a55f36fb36b7451f18f80dd6f55f06f700895240a1255ba49d4201705d04ea48c1e060672103f69e4442d37024ae48e1e76087254861cb60071540e1355be,
0x147d1b35f77024566c12231984406c22298e821f18722118f2251995f06f74502f070e4d603a00103992b4201705d04ea48c1e060672140a1255ba49d18569000895218755d03d55c91557903f69e4442d37024ae48e1e76087254861cb60071540e1355be4ad47a6c50a46e333887133172d32f72c32d72b1f29164891d26037194831c15fd70d4769494751955ef6f347318e5ed6ef47118622c91f22b8df5eb6eb0ab9540000a60e12c895e16141c6b05cd4dd6993dc7102f941113e45246b5c14b76da28c7042da2fa6894464452f959f58a0bf1b488f1b784b2fd27f1b90d26d54575914562ff5741b394003a00103992b03d55c3016bb5526bf17f92c3e639907000206f95b1bb5734566c12231980735620759043d43730065558de95a4502f070e4d64406c22298e821f18722118f2251995f06f71bf56394b56e4201705d04ea48c1e060672140a1255ba49d47d1b35f77024791a55f36fb18395c03f69e4442d37024ae48e1e76087254861cb60071540e1355be4ad47a6c50a46e333887133172d32f72c32d72b4891d26037194831c15fd70d4769494751955ef6f347318e5ed6ef47118622c91f22b8df5eb6eb0ab95418569000895218755d9155791f29160000a60e12c844c95d69f2c75972c359500091403e2c818395c88f1b30f31b50b71b90aa1b70a959a47658843a58442b0001be4574414451ba06f,
0x130124e57f4156c34161b39401bf56394b56e4791a55f36fb47d1b35f770243b2b06f94885b410a4043ad03a00103992b4201705d04ea48c1e040a1255ba49d18569018755d03d55c03f69e48e1e76087254861cb60071540e1355be4ad4891d26037194831c15fd70d47694947519547318e4711865eb6eb0759590053a73ed3aa5306a614f5593ce76368c9550089522cb55e9155798df5722c895e4442d37024ae47a6c522c91f22b8df4406c24566c16067212298e822118f5ef6f321f1875ed6ef2231980a46e32251995f06f73388710ab95433172d32f72c32d72b1f29160000a60e10719602183d236c6913be51701840911d1460055b949814d03814b0371490366fc2c052f3a543e4263ea9415820a147d1b35f77024851c65ff71103a00103992b4201705d04ea48c1e060672140a1255ba49d18569000895218755d03d55c91557903f69e4442d37024ae48e1e76087254861cb60071540e1355be4ad47a6c50a46e333887133172d32f72c32d72b1f29164891d26037194831c15fd70d4769494751955ef6f347318e5ed6ef47118622c91f22b8df5eb6eb0ab95414f5598df5722c895e0000a60e10711b595f8b31800061b492d17d06c55b3e841714e5c74c970a2e944c95d3016bb17f92c18395c07000206f95b0759043e63993d63783d43731bb5730065558de95a0735621bf56394b56e4791a55f36fb,
0x14422cd7004a74788997366f944a2e37084c148089f73e7070da6e40dd96303f9640e19610a46e33388710ab95433172d32f72c32d72b1f29160000a607096641257f88a1bb9621bf56394b56e9155790da6e40dd96343a2af6f848747089172e94a03f9640e19610a46e33388710ab95433172d32f72c32d72b1f29160000a606f9653ab03877f4043b05496e118569000895218755d9155791f29162287910e196122b8df0000a603f9646d947089140575772e94a9155793377300ab9541f291640f1aa5f56fd41f1d560571b4211dd60771f2287910e196122b8df0000a60dd03e96339b52a0323e68c314c8514522f84462d943c2b87104dc7044b66fa48f4888a647c89d47289374671773a7007306ed1bf56394b56e9155790a46e33388710ab95433172d32f72c32d72b1f29161b30fb59d0ff3ed3aa5306a614f5598df5730089520000a606f1bb0db9620ff1ba95b59c47e06e0020719600759590053a73ed3aa5306a63ce76314f55968c9558df5722c895e45830c4442d37164f37024ae48e1e747a6c54406c24566c122519922319822118f21f18722c91f2298e86087256067215f06f75ef6f35ed6ef22b8df2cb55e0735621bf56394b56e9155790089520a46e33388710ab95433172d32f72c32d72b1f29160000a60e19615a41b888f2f86891b766d2fd25d2fb25c6c843058587c1b595f1bb0942ff24c,
0x10940393ab3ce7635496e156677368c7641856832cb55e18755d03d55c1bf56300007194a43b57e03e4051b291496b6cd33474e1ed6ca48c1e048a1d84891d24851c64831c14811bc4791a547519547318e47118647a6c536f74747694922c6e622519922319822118f21f18722b8332298e860672160471d6037195ff7115fd70d5fb7095f36fb5f06f75ef6f35ed6ef5eb6eb0e06e40dd7240db96974c8ab48e9680a696700007194a43b1ba42345996a7912291e422b1e66097220e16eb5ea6e874c8ab48e9680004234590db96972a1f08903346e71f317b0ab4f81ef1771ed1761eb1751e917433930d33730b33330833130732f30632d3055d34f57174f60a696700042345948e96888f1bb8610754841b90fe1b70fd1b50fc1b30fb3012a759d4816e148245930d7174f407096648f8ab74d7226081e45d217b42282e4161bd4141b840c1a14081920393ab5fc70a5fa7065f26f85ee6f04047d20da6e40dd96303f9642287910e19613388710a46e30ab9545496e11856900089521bf56394b56e18755d33172d32f72c32d72b9155791f291622b8df0000a69677991b90cc1b70b11b50a158f45358743958342a1b36d457f41a0740020735621bf56394b56e43a2af6f848747089172e94a06f9658df5722c87d068c7644047d222b8df2cb55e91557943c2b86fa48f4728937306ed43e2bf6fc4974748957326f1,
0x19670004810391f13372c93de9712b64073b36fa49368f2145b71113d136651401414600514d02914b01e14901952338a51b37951736d3de27b3d62623d22576d24526ca4386c642844a1ba4421a343e1934728935fa7065f26f85ee6f07306ed0da6e43366660dd7132291821f08906001ca5ea1850e183336d7401f387122a8ad0ab4f81ef1771ed1761eb1751e917433930d33130732f30632d3055d34f57174f636f35748f8ab74d96f2c87d56ab40c03800103b40d42396a45848145046359c0fb5940dc58f0c95870af5830a003d55c2cb55e56677318568318755d14f5598df5740a696700007194a43b91403e4043001ba2ff0091b39701e660972222a7d20da6e40e196e48e8aa0dd72400007194a43b4041ba45974d96f6cd33474e1ed6ca48c1e048a1d84891d24851c64831c14811bc4791a547519547318e47118647a6c536f74747694922c6e622519922319822118f21f18722b8332298e860672160471d6037195ff7115fd70d5fb7095f36fb5f06f75ef6f35ed6ef5eb6eb0a696700007194a43b1ba48f0e196e96a42240d4584811bb09403a00159c0fb3ce7630393ab1b296b68c76403d55c2cb55e5667735496e118568318755d00007194a43b57e91403e40596d6892ff5743015768de56d2f92482fb2492fd24a00007494a6c391596c0fc1b488f1b90fe1b70fd59d48145996a42240d03a0011bb,
0x117433930d33130732f30632d3055d34f57174f636f35748f8ab74d97694b55f14f5598df5740a696700007107407243b03f1841ba2ff0090384599796fc7386955f41ac47a4b044443e5be1346cc26b0a69670000712ff22b1f10db3d99786f47348985f019f4764a044042f5ba1246c825f0a69670000712ff22b1f10db3d59771e660972222a7910da6e422977f0e196e48e8aa0dd72400007194a43b03f1841ba03845974d97696f74c97445848159c9731b397000877214f5593ce24b8df5742fe6891bb86130124d40596d1bf5632f92482fb2492fd24a91596c6c241700007107494a43b57e03e9753665140143d02521469726c442048089f47c89d43c18c73e70773a7005ec6ec0da6e40dd7232291826081e65ea1850e183336d74022a8ad33930d36f3577174f648f8ab14f5598df5745818c245848159c9731b39701bf5630a696700007194a43b91403e4043001ba2ff00974c97488f1b90fe1b70fd1b50fc0001be1ba1b259c9732d74113d97044ba6992285c113b3db38651e6a814d02952338a3de9712c87d56ab40c3366661f08900380011f387103b40d33930d42396a03d55c2cb55e56677318568318755d32d30532f3063313077174f61e91741eb1751ed1761ef1770ab4f85d34f50a696700007194a43b91403e3001ba14e00948e22836c47d4811464599722e27084c54153e25c514569d22c0a6,
0x133930d33330833130732f30632d3055d34f57174f636f35748f8ab74d97645848159c97b1bf5634234115667730a696700007194a43b03c18603f3010380091841ba98000514b60d14960b2c995568d20c2c05e217c00617f0615553df4102d77044ba5c113b3db38651e6a814f5598df5770a696700018603f0091841f133747d18018214614c97f4285830a06c72591b297c4093c159b47954c04a4571df17e00660771e17d68f74a8a94162e648c4ed70a4cc5d016f5c714b3ea3a43e138d52f03552402a42341156677343e1935ee6f04828a174070b18105118305254e3c940b97d0da6e40dd7236081e645848159c97b0e18330a69670000711be03c18603f3010380091841ba22b1f133714797e6f45f019f73489844042f4764a16c82616fe2c80a696700007130122b0db33740b97d88f1b90f61b70f51b50f40001be1ba1b259a97c9731b30fb0001be1ba59c97b9731b30fb59d4814599790393ab00877214f5594043b03ce24b8df5745496e12fe6891bb8611858601bf5632f92482fb2492fd24a18755d91596c6c241703e97594b55f00007107407243b57e30097a8a974b71e48c4ed6061df5d016f4568433ea3a43d136652f03551401414600514902051c3803d997814d01d14b01c5183743d597743c18c5ec6ec0da6e40dd7231f08906081e60e18331f387122a8ad0ab4f81ef1771ed1761eb1751e9,
0x196e36e8ad1bb9820dd72422b98374c8ab48e9863ec6a15306a614f5590075588df57100007107494a43b91403f3010081854593389878901f38711f11790ab4f81ef1771ed1761eb1751e917433930d33130732f30632d3055d34f57174f60a69670003ed45948e9866a65316a114f5590075583ed1798df5771f08901f38710ab4f81ef1771ed1761eb1751e917433930d33130732f30632d3055d34f57174f648f8ab74d97645848159c97b1bb9844234115667731bf5630a696700007107494a43b18603f03800818498579122977f0e17c622b98336d35436931136731074c8ab72e89248e4f647048a71630d6f82b033898245848159c1003ec6a15306a614f5590075588df5730a696700007107494a43b03f0380081844221bb9846e40db7220e16eb6081e65ea1850dd72400043b45974d22b9835ff0aa87133172d32f72c32d72b1f288700007107494a03f1bb33898277051235e14f5593cf0948df5731ba98018569003d55c18755d0393ab5493b140424d6c241700007194a43b57e91403f30100998107117e00655d3ee17d68f4182ea4162e670c4d370a4cc5c91515c714b3e33913e138d52602d52402b14c97f14797e18305218105154e3c940b97d4848a34828a147c89d74270f74070b73a7003366e70da6e433572a0dd7231f08906081e60e18331f387122a8ad0ab4f81ef1771ed1761eb1751e9174,
0x177214f5598df5733ce0934232a76e14823008611ba88a1bf56300007107494a57f45803f98d89c47a4b17396fc7022d45f41ac44443e6cc26d40e3d755305b17e00617d98b18305218105114d01d14b01c54e3c951837440b2613d50ac6c942f58542e44c1bf4417ef5fc70a18755d18569091556d8df5730a69670000711bb30100942203f33922b0db98c02a52538d1460053e00d314960b5904582c99556d528168d20c41768f2c05e214f55903d55c0393ab4043b05496e118569018755d91556d8df5730000711bb30100942203f44d14a14c17d98b79122977f0e17da0393ab4043b05496e118569000877214f5593ce09318755d91556d8df5731ba88a1bf56300094a57f45803f22a98a97b1bb10059d4814599883ec6a15306a614f5590075588df5711849850099810393ab5493b140424d30097a03e97518755d91596c6c24171bf56394b55f00007107407243b57e9894ee71430448d8a945647a74b71e6de29f6061dd4208354181c24101af4081925fe70e5f66ff5ee6f00da6e441c7b52287910e17c636931136731072e89247048a6f82b033898722b98336d3540dd72474c8ab48e98642383c3ec6a15306a614f5590075588df5710a696700007107494a43b91403f30100818545998834f45647a74b71e6de29f6061dd4208354181c24101af4081925fe70e5f66ff5ee6f00da6e441c7b52287910e1,
0x143b22a0e19946cd33474e1ed6ca48c1e048a1d84891d24851c64831c14811bc4791a547519547318e48e1e747118647a6c536f74747694922c91f60872560672160471d6037195ff7115fd70d5fb7095f36fb5ef6f35ed6ef5eb6eb0e07d222b9910dd9920a696700007107494a43b57f4049938f459b47958542e58943d4573044412ca4452d43388160ab4b33312d07154ee6ff4a15bf4b07034b148d8a94778981f180747b66974b7207356f60053a867465929355a3ed3aa5306a600877214f5598df5733ce0931ba88a1bf5630a696700007194a57f0dd9928d00aa87133172d32f72c32d72b1f28873399900da6e40dd98e0e182c30086159d0ff3ed3aa5306a600877214f5598df5733ce0931ba88a1bf56300007107494a57f40422b99189c47a4b17396fc7022d45f41ac44443d5888f459b47945798f58542e4417ef0053a867465929355a3ed3aa5306a600877214f5590a69670000718de3cf40422b0db3399904ee48d74d7143046061df36b73f7306ed0a696700040422b0db33945798f8f459b47958943d58542e4571df4451ac44119f60771f5f56fd5f16f50053a867465929355a3ed3aa5306a600877214f5590000718de3cf22b0dd98e8f459b47958943d58542e4571df4451ac44119f60771f5f56fd5f16f50dc6e40e182c0db98c22a98a3389820053a867465929355a59d0ff3ed3aa5306a6008,
0x10943008611ba97b59d48145930d18755d42117141b15941314233887142317b91555b1f289003d4011ef1551eb12032f2c20ab4b31ed1311e912f3312d032d2cf5d34f57174f65d14ed41f7ea5cb4d85c34be5bb4a06ff4a15bf4b07034b148f8ab48d8a948b8a84878a547f89e4778981f180747b66974d72474b72074971c74571473d7047356f61bf56394b55f6c341657f41543b9970a69670000710740720dd99948145996959c97b4228361bb86118586030124e4161bd4141b840c1a140819291557e4047d22286e622b18422518022317f22117e5fc70a5fa7065f26f85ee6f05ea6e80da6e41bf56394b55f6c341643b99721f66f22d8ac0000710740720e00dc99898d45948303e0016e12a603b40d4239960da6e40e182c22a9950393ab4049930dd9925496e156677359d0ff1856903ed3aa18755d03d55c0087725306a691556d14f5593ce0933008618df5731ba88a57e9891bf56394b55f00007107407243b9974826e02a74599690000713010db4239964826e02a745996942240d03a00103f77f0da6e42287910e199400007194a43b30103c1845670dc03822a9956cd33474e1ed6ca48c1e048a1d84891d24851c64831c14811bc4791a547519547318e48e1e747118647a6c536f74747694922c91f60872560672160471d6037195ff7115fd70d5fb7095f36fb5ef6f35ed6ef5eb6eb0a696700094a,
0x12402c123e17d6b36a840503d55c2cb55e18568391556d8df5730a696700007122847b22a1ec3391e81ea1ee1bb30140641041c00800303e3ea03942199f8901f11231f31255ba7934414305850ab00007122822a1ec1e81ea1ee1bb40a6c83d499e0625553da1800066986b117f8195523d103d55c18755d18568318395c00091441041c03e03942117c2c840f99d0625553da1800066986b117f8195523d140e26c6cc43f5890ba3d937b6611f728c7a93d40ab5844306c926040b3c36937fc18395c2c37502c92402c123e17d6b36a840542029e0380016de47b03b7aa59b0f71856833eb6a903f3b000200014d6cf54976900935e2cb55e18755d03d55c5137703e70e841d2913e30da41928641728241527d3db0c341127540725540524e91556d14f55900755859746a6db46b59345c6d745d6d54576d345158b4456cf4466c541f3cf0943008618df5734561de4531d144f1c544d1c044b1bb4471b244019e43d18d00583b1ba8334446c622a91f94b55f6c341657f41543b9975f77025fb7095fd70d5ff7116037196067212298e80db6e85eb6eb21f1875ed6ef22118f5ef6f32251995f06f70e09980dd99900007107407222c99c6ce73989b22d6c50db6e85eb6eb21f1875ed6ef22118f5ef6f32231982251995f06f70000e147a99b00103940c03b40e00003c03e6ab56742299a3b003e77154976940524e3cf,
0x11b95ea1b75e91b55e81b35e72fd24a2fb2492f92482f72476c29a257f9a31bf5630749a094b55f0739a10000719a441543b41a0749a00739a100007157f9a341743a4190749a00739a10000716c257e9a24176c324f57f0973025611be56094a56243a4180000710739a18901f116e1f31705d04ef71530345747b6df29e42199f03800103b7aa59b0f71856833eb6a903f3b000200014d6cf54976900935e18755d03d55c5137700057a741d29141928641728241527d41127540725540524e91556d14f5590075583e70e83e30da3db0c33d30a53cf0943008618df5731ba88f1b90cc1b70b11b50a11b309859746a6db46b59345c6d745d6d545758f4506d345158b4456cf4465874365834266c541f58141e4532f944f2ec44d2e944b2e41ef1444472da4432ce1eb11843f2c043d2b91e910d3388ad7114df70d4d270b4cb7094c45c54c37054b97014aa1ed6ca5b94996fd49a6fb4925b749122b5f948c1e04891d24851c64831c14811bc47d1b34791a547519547318e4761a047118636f74722c99c47a99b2298e86067216037195ff7115fd70d5fb7095f77025f36fb5f06f75ef6f35ed6ef5eb6eb0e09980dd99957f4156c341643b9971bf56394b55f0a69670000710740729a08901f11331f31355be4b27032d344543f5890ba3d937b6611f728c7a93d499e6cd26c40f99d6c926040b3c36937fc2c37502c9,
0x18994421a347489543e19374671760271674270f5fe70e73e7075fa70673a7005f66ff7366f95f26f87326f15ee6f000755803d55c18755d91556d14d6cf0095fc4049a90a696700007594a8de1bb03f22b0db9aa7a73e70e83d30a559746e58342a0040004521d043e1930039a76027165ee6f00da6e40dd9a822a7d742299a56677318568303f3b003d55c54976918755d6aa65c3ec6a15306a60075582cb55e91556d0e19a643a41957f0933cf7720095fc14f55900007594a8de1bb4049a90ef3e97945984745bb4a048f8ab48b8a84551d747789874d72474971c60571b7356f60a69670000751bb42322b0dd9a82ad6f848b3366e75b510733572a32d7261f08163332ff3312fe32f2fd0ab8207154ee1ed8be1eb8bd1ef8bf1e98bc48d74d33998f6061df45647c59b0f73eb6a93e70e83e30da3db0c359746e59345f58b4484521d044e1c44461b14708916027165fe70e5f66ff7306ed72e6e914d6cf36b73f22a7d70e19a643a41957f09342299a5667731856836aa65c3ec6a15306a60075582cb55e03f3b05497693cf7720095fc14f55918755d03d55c91556d0a696700007594a8de1bb4040030db9a799422b60300007594a43b0e19a67723ce24b14f5592fe5eb0095fc8df5731ba88f1bf5ed1b95ea1b75e91b55e81b35e730324f2fd24a2fb2492f92482f72470000756c39a524b3cf0942fe5eb1ba88f,
0x18a874971c1f18071e912f5bf4b047b6691eb1205bb4a04778987356f60a69670000751bb3ed4052294220dd3393e79ad8a64894e07467187112f86031d045346e5cd1605960e841d6613e67a73d39ab18400617d08318105118305d00400056440a54e3c95523d717f07e0036e242117140b12640f1363388165624023e40e03d80ba1f28cf0ab4b33312d05d14ed41f7ea5944655884405bb4a05bf4b07034b148d8a948b8a84511ca4451ac47789844119f4239a81f180747b66974b72074971c6017135f56fd7356f65f16f50dc6e40db9aa18755d91556d3ec6a15306a60075580e19a643a41957f0933cf7720095fc14f5594049a90a696700007594a8de1bb03f22b9ac89547549b7326f26fd2bf5ef1935b911c43f42a4093c15820a554c04e0a69670000751bb03f22b0dd1f33391853d39ab00618306918105717d0831858355593e75513d017f68056440a41c2f64182ea4142e24102d740c2cc4082be42130270c4d37084c57044ba7004ab6fc49b7104e03366e75c91515c51455c113b5bd12a5b911a5cd15e33572a32d7261f08163393043332ff3312fe32f2fd0ab4f07154ee5d14ed48d8a974b71e6061df45647c59b0f73eb6a90020000057a73e70e83e30da3df0ce3db0c33d70b43d30a559746e59345f58f45358b44858743958342a4888a64521d04848a344e1c448089f44a1ba47c89d4461b1478,
0x174d7226081e44228361859b030124e6c39a540c1a15f26f84081925ee6f04161bd5fc70a4141b85fa70691556d2287910e19a643a41957f88a94b56022b8141bb9af0a69670000751be8de4050db1b21b49b20061818b41838b72fa5e918755d17d04f17f0500000759143001842c954e1b79b188f1b98bb1b58b91b78ba1b38b80001be9141ba3001859b08ad33930436f34f45647c7154ee59b0f748d8a93eb08874b71e56540b6061dd4208354181c24101af4081925fe70e5f66ff5ee6f041c7b50da6e40dd9ae18477f22879122b9ac0393ac03e7994049a90e19a643a41957f09368d94c3cf7721b95ea1b75e91b55e81b35e70095fc2fd5aa2fb5a92f95a82f75a794b56014f5592cb55e91556d0a69670000751be8de1bb9af89547549b7326f26fd2bf5ef1925b911c43f42a4093c15820a554c04e3d27a73e79ad0040000036e23388161f28c63e40773d805e1eb1200ab4b31e912f3312d05cf4e655e3f35523d75bb4a05bf4b07034b148b8a841b1c840f1aa4778981f180747b66974971c6017135f56fd7356f642383c18477f22879122b9ac0393ac4049a968d94c2cb55e0e19a643a41957f0933cf7723ec6a10095fc5306a614f55900755891556d0a696700007594a8de1bb03f0dd9ae4e04888a67112f874671845346e6031ce5cd1605960e841d66140f1aa5f56fd4211dd60771f1f28c65cf4e648b,
0x180747b66974b72074971c7356f60dc7d24059b50e19a643a41957f88a22b8141bb9af94b5600a69670000751be8de9b61e442240d60972303a0010dc6e403f77f0db9b40393ab5496e15667731859b030124e6c39a503d55c18755d91556d2287910e19a643a41957f88a94b56022b8141bb9af0000751be8de4059b500617d8ae1838b51818b217f8af2f65e71b29b21b59b33386e733572a1f08901f317b0ab4f81ef1771ed1761eb1751e917433730b33330833130732f30632d3055d34f57174f648f8ab2c87d074d72268c76403a0016081e403f4114228364161bd4141b840c1a14081925fc70a5fa7065f26f85ee6f003d55c2cb55e2287910e19a643a41957f88a94b56022b8145667730393ab5496e11859b030124e6c39a51bb9af18755d91556d0a69670000751be8de4050db9b46fc7386955f41aa47a4b140e3d47022d45526bf17f8b14444401838b62f85e85890b718755d0a69670000759142293001840db03b2c93391b59b36fc5f41aa73869540e3d447a4b15526bf7022d418378e4444402fc5ea5890b91b888f1b79b117f05054f3c540b19d5f16f47348984764a16fe2ca44043258587c03a0010393ab5496e103d55c2c87d068c76403f41156677318755d2cb55e3386e733572a1f08901e91741eb1751ef1771ed1761f317b0ab4f85d34f533130733330833730b32f30632d3057174f648f8ab,
0x147759a47618755d2cb55e18568358442b2fb25c2fd25d2ff25e6c842c06e0020759b61bf56307356294b56e91556d0719a40008de3d403e1ba0394414579bb00103992b03b7aa40a12540e13541d16141915441714e4151484201701f28905d04ef1f11237153035ba79345747644142b59b0f75850ab03d55c18755d06e0020759b61bf56307356294b56e1ef14418568391556d0a69670719a40008de22822a48d3391ec5c45c65c85cc1e81ea3d43ea5bf03e1bb9ba6e23e40e03d80ba59446058843a1ba95b4502f04442d34566c14402c970e4d63388ad6fe49e4861cb36f74747694922c91f22b9b822319821f1872255f72215f52298e86067216007155f46fe5f06f75ed6ef3693323653300e06e47024ae7386950dd6690093aa3ec3a667465929355a5306a614f55906e0020759b61bf56307356294b56e91556d0719a40000038de0da0a547b9b96e23d80ba3e40e058843a5944604441ab4501c91ba8320093aa3ec3a667465929355a5306a614f55906e0020759b61bf56307356294b56e91556d0719a40000038de0dc5f560122b9b88ac22c6e622918222b1840e16eb22518022317f22117e21f17d00040443a5eb9b70f359a47c1b28cb4573044552fc4412ca3388711f28c61eb12032f2c20ab4b31e912f3312d032d2cf7154ee5cf4e67134e75bb4a06ff4a15bf4b07034b148d8a948b8a84778981f1,
0x11ea1ee3e43d43d23ea03f9c19be2ff25e2fd25d2fb25c4563036c842c58442b7144ef4407935d116e5bb1231f08901f39bf03a0010399bd1bb9ba18568303d55c18755d06e0020759b61bf56307356294b56e91556d1ef1440a69670719a40008de22822a36a48d3391ec5c45c65c85cc3341e843e1ea44644e3d43ea5bf03e9c07aa41d16141915441714e4151480001865c45c65c85cc18403b1f39bf4096a92405650832c800b17c0062c190b1830722c72301810622c522617f04a2c321655d3ec6a13ed5553db6993dc54d3bd6913be42029e41928641127540925a3006896d745b6cf4446c74252f959f5920d758a0bf5820a11b487c1b30f36de47759a47618755d2cb55e06e0020759b61bf56307356294b56e18568391556d0719a40008de43e44644e3ea03e1ba03b5852fa2fc2fe4579be7fc2c921b2c16bd2c32206923c35523d16963d240a12540e1351f28901f11235ba7934419bc2cb55e91556d0008de22822a36a48d3391ec3341e81ea1ee3d43ea5bf03e1ba0399bd4056a92404201702c87491f28901f116e5d04ef7153034579bb2ff25e6c842c06e0020759b61bf56307356294b56e18568391556d0a69670719a40008de36a48d3391ec3341e81ea1ee3d43ea03e1ba0394419bc00b2c35902c123e2c921b2c721a2c521917e9186a84056923c342029e40a2603006892f959f1b487c1b30f36de,
0x11ea3d85bf9c360817c7502c200b2c190b1830522c921b2c721a2c521954e3c26923c340a1255ba7934419bc1bb86130126c03800140f13603b9bf6cc43b1f28904442d31f11347024b25bf9c018568303f9c128e00a3eb3a23d336728b58452f03551701814600514b6683d57a92911f928d1f71490203e56e266037b51c37a03d55c2cb55e5497693cf35a51377018755d14d6cf0093aa3ec3a667465929355a5306a614f55906e0020759b61bf5630735622298e836b74536d7464861cb48c1e06067216f948a5b54895c74ca5c94d15cd4de3356cb4891d26037190ab6041ed6ca4791a55f36fb4769494711860a59b90db6e85eb6eb4831c15fd70d1e910d5b749147318e5ed6ef43f2c06fd49a1eb1185b94994751955ef6f34472da7054b947d1b35f77021ef1445c54c34811bc5fb70944f2ec70d4d24851c65ff7113388ad36f74722c91f22b9b86007155f46fe0dd66994b56e91556d0a69670719a40000038de47b0e13d99c23c054d04d40925a1840066c74251810855820a118307656540b1b487c55f3f417f05017d04f42029e1b30f341a28954f3ca6de47759a4766d846140a90c1bb0ab4563034502f06c842c58442b7144ef70e4d94407936fe4a25d116e5cb1565bb1231f08903006661f310a3372ae4043b018755d1bf56394b56e0a696700091454806f22822a47736c48748d3396f85b41ec1e843e,
0x106e0020759b61bf56307356294b56e91556d1e910d5b74911eb1185b94990a69670719a40000038de22836c47247448848d3396f85b41ec5bc5c05c84421ee3d85896cd03f9c52406a84092c800b5650832c190b17c0062c723718307b2c32252c521d1810576a53f95613f86993dc6953ce5513cd17f81941d29141127540d26542029e40e26c6db4696cf4446cb43530084b5960e558a0c05860b11b68c41b30f36de47759a4764563037144ef5d116e3eb6a93e31523db13c1f08903e78c01f39bf03a00118568303d55c18755d2cb55e14d6cf0093aa3ec3a667465929355a5306a614f55906e0020759b61bf56307356294b56e91556d5cd4de1e910d5b74911eb1185b94991ef1444532f97114df2fd2692ff26a0a69670719a40000038de47247448848d3391ec5c05c45c65c84424463d85896cd03803e9c44776df29c3eb3a24563032fe74952f0357144ef1bb8611460055d117030169814b60d14960b4216b317c0061815932c400b2c16bd18305d2c92222c72212c32205523d16963d203800103b9bf18568317f81903f3b040e13541113e40711440510a1f28901f113303d55c2cb55e5497693cf35a51377018755d14d6cf0093aa3ec3a667465929355a5306a614f55906e0020759b61bf56307356294b56e91556d1e910d1ef1440a69670719a40000038de36a48d3395b45b61ec5c05c45c65c85cc334,
0x17024b25bf9c33d99c24532f91ef1444472da4432ce1eb1181e910d3356cb5cd4de7114df5c94d15c74ca5c54c35c14b87054b97014aa5bd4a91ed6ca5b94995b74915b54896f948a3388ad48c1e04891d24851c64831c14811bc47d1b34791a547519547318e4711860ab60436f74736d74636b74547694922c91f0a59b922b9b80db6e82298e86067216037196007155ff7115fd70d5fb7095f77025f46fe5f36fb5ef6f35ed6ef5eb6eb03d55c18755d06e0020759b61bf56307356294b56e91556d0dd6690a69670719a40000038de47b0e19c96a93e715f3e31523db13c14d6cf0093aa3ec3a667465929355a5306a614f5590000038de5c05c85cc3eb1f19c84056a92404201702c87491f28901f116e0008de36a1ec3341e81ea1ee1ba2fe1840395d13ea9c799d17d0832c92225644046963d241d29141127542029e40e26c6db4696cf44430084b5960e558a0c01b68c41b30f36de47759a47606e0020759b61bf56307356294b56e91556d2fd2692ff26a0719a40008de4464523d85896cd03e0394579c63cf55105940d2651846bf6cb43518308617f0845860b156540b1b68c442029e1b30f36de47759a4764563037144ef5d116e3eb6a95533d83e31523db13c3d712b40e26c1f08903e78c03006661f310a3372ae4043b05497693cf35a51377018755d14d6cf0093aa3ec3a667465929355a5306a614f559,
0x14b047b9cb0a69670000038de5d003f1851f39d077f03e7640393ab4047d21859cd0dd72022879100091400854868c22c7380e022a74b9cf89172e6e947148b0da6e45b51070dd8070a69670003ce0e06f81f19ce8354181c24101af4081925fe70e5f66ff5ee6f04211dd41c7b50da6e460774c0dd72036733136573836973922879100091400822c7380e022a18574b9cd40d4237d756677303a00140576418568303d55c18755d00091468c0e022a03803e9cc6d443c18c43a1841b28cd22a9ca5ec6ec5ea6e80da6e40e19c97386950dd6693cf35a5137700093aa3ec3a667465929355a5306a614f55906e0020759b61bf56307356294b56e91556d0719a40000038de47b9cb1071f07f45b448b1f31716f92af43b4125d14ed3388ad57f98a48d8a936f33445947f74b71e44543b6e12a66061dd6cd26c42383c42083530086018477f4181c24101af40819240f1aa03e7640393ab2286e641c7b54047d254976918755d68d7632cb55e06e00207356294b56e21f66f22d8ac5ee6f05f66ff5fe70e5f56fc22117e22317f2251805ea6e847089172e6e90da6e40a69670719a40009143ed3ce0080740dc7390e022a9ca0061838b51818b217f8af1b28c41b784b30126c17d6b342017040f1364071141f28901f19c83ea9c75d04ef7153034579c60389c418568303f9c52ff26a2fd2691bb0ba6cc43b58843a4442d3,
0x10719a40000038de9d700618105117d08318305d54e3c956440a5523d717f07e56240203e9d356677318755d0009146ab68c0740e01e841e40e42040a1849d66d443c18c43a1841b28cd5ec6ec5ea6e80719a40003ce0721be06f22b0db9d50b65890ba1b28cd1ba8320da6e43d91340dd8070a69670003ce1be06f5be0e022b1f19d417b1f28c61eb1205d34f55cf4e65bb4a048f8ab48b8a84778981f180774d72474971c7356f60dc6e40db6e85eb9b743b8f342299a40576403d55c06e00207356294b56e0a69670719a40009146ab68c0740e01e856703e9d377356740c1856834237d703f3b04053ab0389d16aa65c2cb55e3ec3a65306a667465929355a5497693cf35a51377014f55918755d91556d0e199b47b9cb0000038de22a9d235636e8ad74c8ab3392af48e4f56f89ce5d21791f08901f39d043b41257f98a45947f6e12a642383c30086018477f03e9cc06e0020759b61bf56307356294b56e1e912f1ed1315bf4b02287911eb16b1ef16d5d14ed48d8a974b9cf0e199b73989b22d6c547b9cb68d7632cb55e5497693cf35a51377018755d0093aa3ec3a667465929355a5306a614f55991556d0a69670719a40000038de22a0389d100514b6681470352911f928d1f714902052e3a266037b51c37a3ea0873d805e56440a5523d742117140f13614d6cf0093aa3ec3a667465929355a5306a614f5595bf,
0x14532f97114df3388ad36f74794b56e40711440911d41113e5c14b847d1b35f770203800103b9bf5c94d14851c65ff7115c74ca4831c15fd70d03d55c03f3b040510a1f28901f19d95cd4de4891d26037191ef1445c54c34811bc5fb7091eb1185b94994751955ef6f31ed6ca4791a55f36fb4769491e910d5b749147318e5ed6ef5b548947118622c91f5eb6eb5496e118755d91556d0a69670719a40008de0e122a1840054219dc0061838b51818b217f8af18755d00091418417c3001b39db88f1b38b21b58c11bb8613012601b90aa1b70a96c842c58442b54f0514407931800065bb12518305d40b92b5523d117f81903d55c18755d06e0020759b61bf56307356294b56e91556d0719a40008de22822a1f341018403e03942117c40f9da0000057a700935e3e715f3d311b3cf10800755851377014f5590039d80008de5b45b85cc1f19d935a5130133ce35d14e5560065558de9d70000039d89d003e77142317b1849d641b15941314240b12642117140f1361f28c61eb1205d34f55d14ed41f7ea5cf4e65cb4d85c34be5bb4a048f8ab48d8a948b8a84878a547f89e47789874d72474b72074971c74571473d7047356f60dc6e40db9d51f19d422a9d21e912f0e199b5bf4b047b9cb06e0020759b668d7631bf5630735626aa65c3cf35a3ec3a694b56e2cb55e6746595137705306a691556d29355a14f5590a6967,
0x14692fc84b5960e51b69e22ff26b6cd9e03e238f52602c3da38314800551e6a814701451536114b8ee3d12153d421b3d82222c87fc14f5592cb55e06e00207356214d6cf0040000075581bb8610759b61bf56394b56e91556d2c32200039d80719a40008de44644e4520083001b240f6972c068e6939e30d71b488f59345b1b95a66d62832fc7862f99e130356406e0020759b61bf56307356294b56e91556d2fb2680719a40008de44e1ba1b240f3d96cc1b69e288f1b559f1b95a40759b61bf56394b56e91556d0008de1ba1b21b62f99e193d1b90d91b50bf59345b58b4446d62846ce2732fe6892fb9df5899de1b79dd2fd2692f926706e0020735621bb8610759b61bf56394b56e91556d0719a40008de44644e3001b23d93db3e36cd9e00bf1b488f58b4441b95a56ce27006e0020759b61bf56307356294b56e91556d0719a40008de4461ba1b21b62fb9df88f1b90b91b50b70001be1ba1b21b65899de2736cf4442fe84b58a0c006e0020759b61bf56307356294b56e91556d0719a40008de4463003db2fc1b79dd3bc69021854c04a2c87fc3d27a717e9186923c33e728f40a1256db4695ba7932fe84b5960e544142b1b688f58587c1b39db1bb86130126c2fd2691b90b91b50b76cc43b58843a4442d37024b25bf13540f9da2c37502c123e17d6b36a84052cb55e06e0020759b61bf5630735622298e847a99b,
0x18e82231982251995f06f747a99b43f2c06fd49a4472da7054b944f2ec70d4d24532f97114df3388ad36f74794b56e40711441113e5c14b847d1b35f770203800103b9bf5c94d14851c65ff7115c74ca4831c15fd70d03d55c03f3b040510a1f28901f19d95cd4de4891d26037191ef1445c54c34811bc5fb7091eb1185b94994751955ef6f31ed6ca4791a55f36fb4769491e910d5b749147318e5ed6ef5b548947118622c91f5eb6eb5496e118755d91556d0a69670039d80719a40008de0e122a1840089e700618305d17d9e45523d117f81903d55c18755d1819e51b30f359a47606e0020759b61bf56307356294b56e91556d0719a40008de22822a36a33443e44644e4521f01f340641018403e03900830045740f9e679344142b5bb12558587c40b3c21b58b354f05106e0020735621bb8610759b61bf56394b56e91556d0719a40008de22822a1f30393001b21819e51f128c00a65b36928f60929160a28b5843d32581460056c742514960b2c400b2fe7495820a12c921c14b8ee1b487c3d49bb58442b4407935bb12540b3c36939e368f3b454a04314f55929355a2cb55e14d6cf0040000075581bb8611b30f359a47606e0020759b61bf56307356294b56e2c32202c72216963d22c16bd5523d191556d0719a40039d80008de22822a36a33443e44644e4521f01f340618403e03900830045740f17d9e428d6db,
0x14c34811bc5fb7091eb1185b94994751955ef6f31ed6ca4791a55f36fb4769491e910d5b749147318e5ed6ef5b548947118622c91f5eb6eb5496e118755d91556d0089e70a69670719a40008de0e122a1844209ec28d6db4692fc6892f95a15960e52ff26b1b69e23d89ea17c0062c16bd18305d5523d16963d217f81903d55c18755d06e0020735621bb8610759b61bf56394b56e91556d1819e52fb2680719a40008de22822a36a33444644e4521f01f341018403e0390093001b26cc40f9eb6a24407933da3853d53755bb12551f02351801a40b3c314600514b60d6937fc2fe74914d0221490202c922251c38014f5592cb55e0735620759b61bf56394b56e91556d2c32200008de22822a36a3344461f01f31840390091ba6972c017d3d89ea9df1b784b2fa6892ff9e82fd2692f926714f5591bb8610759b61bf56394b56e91556d0008de4460093006df1b26cd9e900514701f14d03814b03714903651d38152f3a53d826a3ea29c00014e0096df6cd2ff9e893028b58466f3981466a828d1fa3e728f51f3836633846db4693db9dd2fe6892fb5a25960e52fd2692f92671b69de6cc43b58843a4442d37024b25bf13540f9e61b30f359a4764563037144ef1bb8615d11703016984219dc00400014d6cf00755814f55929355a06e0020759b61bf56307356236b7453356cd48a1d860471d48c1e060672148e74b229,
0x14894891d24811bc4791a547519547318e47118647694922c91f14f55918755d91556d5eb6eb5ed6ef5ef6f35f36fb5fb7096037190a69670008de0e122a9ee3c340a1256937fc5ba7932c924044142b3eb29d2fe66d2fb5a258587c6df9e91b688f1b39db1bb86130126c2fd2691b90b91b50b76cc43b58843a4442d37024b25bf13540f9da2c37502c123e17d6b36a84054209ec0089e703800103f3b003b9bf5496e103d55c18755d2cb55e06e0020759b61bf5630735622298e847a99b5c74ca4831c15fd70d5c94d14851c65ff7114472da7054b93388ad36f74794b56e91556d40510a40711441113e1f28901f19d95cd4de4891d26037195b54891ef1445c54c34811bc5fb7091eb1185b94994751955ef6f31ed6ca4791a55f36fb4769494711865eb6eb1e910d5b749147318e5ed6ef5c14b847d1b322c91f5f77020a69670719a40008de0e122a1849ed1355be4b240f9eb7032d344543b6cd9e91b30f36de47759a4764563037144ef5d117030169806e0020759b61bf56307356236b7453356cd48a1d860471d48c1e060672148e74b2298e82231982251995f06f747a99b4472da7054b944f2ec70d4d24532f97114df3388ad36f74794b56e41113e5c14b847d1b35f770203800103b9bf5c94d14851c65ff7115c74ca4831c15fd70d03d55c03f3b040510a1f28901f19d95cd4de4891d26037191ef1445c5,
0x194b56e91556d1849f34239f12287910e19ef3388710ab48d4704895b410a4049f233172d32f72c32d72b0a69670719a40008de1f322a5cc9f477f03e0010393ab03b40d5496e156677303d55c18755d91556d0e19ef0008de2294224051849f38ad3392af36f3136f89f072e92943b8f306e0020759b61bf56307356294b56e91556d0e19ef0719a40008de1f322a4049f272274c8ab0da6e448e4f50dd7235d217b6081e40a69670000e01f32294239f148b4708915b510972e9290a69670000e01f322a6f84049f09bf03a00103f4111f289003992b5667731f19d91ef1441eb1181e910d18583c5cd4de5c94d15c74ca5c54c31ed6ca5b94995b74915b54893ec0ff4222a642029e4898a74858a44838a24818a040e26c47989a40a26047689747589647389447189259c47e6e047f6de47774734774334174133e73f33b6cc43b73732c6c842c73432973331f73131b30086172f3134581e54561de4531d144f1c544d1c044b1bb4441ab4431a444019e43f19443d18d43b1851ba83136e5f922a9ee6087256067216037195ff7115fd70d5fb7095f46fe5f36fb5f06f75ef6f35ed6ef5eb6eb03d55c18755d06e0020759b61bf56307356294b56e91556d0a69670719a40008de0e19ef7693cf7725483b000969003e6831849ed40510a1f28901f19d91ef1441eb1181e910d5cd4de5c54c31ed6ca5b94995b74915b5,
0x17356f60a69670001861f318403f0dd9fa9d642117140b12640f1365d14ed41f7ea5bb4a05bf4b048d8a948b8a847789847b66974b72074971c7356f60dc6e46aa65c0db9d51f110768d94c3ec6a13cf7720075585306a614f5592cb55e06e0020759b61bf56307356294b56e91556d0e19ef22a9f61e91030a69670719a40008de1f31845b50089f939b52a0323e68c314c8511b30fb4521d04461b143c18c59d0ff6027165f66ff5ec6ec1ba8320da6e40dd72474c8ab48e4f55d217b3ed3aa42240d00894c03a00168c7645306a614f55903d55c2cb55e06e0020759b61bf56307356294b56e91556d0e19ef22a9f60a69670719a40008de1f356740503803e9f86ea0dc6e472f8910db6e847148b6f92af5eb9b75b510943b8f306e0020759b61bf56307356294b56e91556d0e19ef0a69670719a40008de1f33394049f704e3d27a754d3c13e707c4089f55613fc41c1605cc9f400400000969003e6831849f34049f24239f122879100755891556d0e19ef0039d80008de1f322a9f689547549b7326f26fd2bf0dc6e443f4240db6f06c72595ef1925b911c06e0020735623008601849f34239f12287910e19ef0759b61bf56394b56e91556d3388710ab48d4704895b410a4049f233172d32f72c32d72b0a69670719a40008de1f322a4089f58a64894e07467187112f86031ce0dc7b54538ef41d1610759b61bf563,
0x140941103e420a0048b5b57f44708911f18076f92af72e9290dc7d243b8f306e0020759b61bf56307356294b56e91556d0e19ef1f39fe0a69670719a40008de22a3394049ff8a64894e07467187112f86031d05cd1604538ef41d6613e639866e93028b5841466a828d1fa51f3836633843db0645553df4109fd42117140f1365d14ed5bf4b048d8a947b66974b7200dc6e442383c0db9d50040003ec6a13cf77214d6cf33887130086000969003e6830ab48d4704891849fb5b410a4049fc22a9f633172d32f72c32d72b00755829355a5306a614f55906e0020759b61bf56307356294b56e91556d0e19ef0a69670719a40039d80008de1f39fe89d47d4ba73a7017052d95f71b14474436cf2745c113d0a696700006f1f322b3013390dd4109fd48b6f96e047048c3366e70aa8713399f75b510932d72b32f72c33172d33372e33572f0a69670008de1f34049fc39b52a0323e68c314c8511b30fb4521d04461b143c18c59d0ff6027165f66ff5ec6ec1ba8320da6e40dd9fa3ed3aa0089f903e9f80393ab5b410a5306a614f55906e0020759b61bf56307356294b56e0e19ef22a9f65667735496e118755d91556d0719a40008de1f31844059fb00617d08318105118305d56440a17f07e54e3c95523d742117156240240b12640f1365d14ed41f7ea5bb4a05bf4b048d8a948b8a84778981f180747b66974b72074971c,
0x17923e739b3d036552a03251501714c6a851f3863da0c258a442446a041ba97b59d4802fd24a2f92482f72476ce2756e02a76c224e300a032ffa021475df28b65a3eb16f5d14ed48d8a974b71e6061dd420a000053a73ed3aa00894c3ce76368c7645306a614f5592cb55e06e0020759b61bf56307356294b56e91556d45996940618a5ec6ec4081925ee6f04101af5f66ff47c89d73a70048089f73e7074888a67467171f08901ef1771f39fe1eb1751ed1761e91745d34f548f8ab74d7220da6e40dd7230e19ef6081e44229f30a69670719a40008de18422933940541d03ea0513b3db0c35c04ba58b4447052d90a696700006f33947d1f16cf1bb446a046892fd2a32fb2a22f92a16e148059c97b1bb86106e0020759b61bf56307356294b56e91556d0719a40008de4582fe300a032e37084c544b44e5c51456d327b3df38a52202914c6a851f3863daa0114f55906e0020759b61bf56307356294b56e91556d0a69670719a40008de33947d4811f10091462ffa022d94474437044ba6cf2725c113b0a696700006f33947d1f12ff3daa016a851f38614d0323da22852b39b6983dd3e62385550606a43fa1475df17c00656184c28b65a1830861810853eb24117f6805654076a940803a0010393ab5496e118755d03d55c3ce7632c87d00053a73ed3aa00894c68c7642cb55e91556d5306a614f5590008de18440541d,
0x147318e22c91f5ed6ef2ffa101bba0f2c9a0e0a69673e6a11185a0d0719a40000e133922a3001b22fca1339f006a0c0003e8a12399006a0c0003e6a115748dea0b0002ffa105738dea0b0001bba0f5728dea0b0002c9a0e5718dea0b000185a0d5558dea0b000006a0c7a73d304e3e707c00400054d3c15613fc00969003e68340819241c7b5184a082287915ee6f022ba090da6e40dda0a1f39fe0e19ef91556d0075580039d80008dea0b8c61eb1201e912f5cf4e65bb4a05bf4b048b8a84778981f180747b66974971c7356f60a69670001f20dda0a39b52a0323e68c314c8511b308f0087724521d04461b143c18c57e0943ce9d56027165f66ff5ec6ec1ba8320da6e414f55906e0020759b61bf56307356294b56e91556d0e19ef0719a40008de22b0dca0939b52a0323e68c314c8511b36d445234744633843c31b43a31374671773a7007306ed72e6e90da6e40dd72300894c6081e468c9cc03f77f4229f30393ab404a0736e8ad339a0622879114f5592cb55e06e0020759b61bf56307356294b56e0e19ef5496e118755d91556d0719a40008de18422aa0831372e92943b8f306e0020759b61bf56307356294b56e91556d0e19ef0719a40008de22a36f404a0777f03ea0541c7b50dd7236081e44229f30393ab4049ff5496e118755d91556d2287910e19ef0008de18422a339a062f87104e04538c35cd15e43c,
0x15c94d15c74ca5c54c35c14b85b74915b548907541948c1e04891d24851c64831c14811bc47d1b347519547318e47118643b99422c91f5eb6eb5ed6ef5ef6f35f77025fb7095fd70d5ff71160371960672147a99b07356257f88a1bf56394b57b0a69672c9a0e185a0d0719a43e6a111bba0f0000e133922aa164ef5d11707153034216b345747617c9db59b0f31b2a1448c1e060672106e00207541943b99457f88a1bf56307356294b57b4071145b749103d3af03f3b05496e118755d91557940510a5b54894711865eb6eb1f28c04891d26037194751955ef6f347318e22c91f5ed6ef0a6967185a0d3e6a110719a41bba0f0000e133922a300a1588f1b70e51b50d759746959345b1b95a66da28d6d62832fca1306e00207541943b99457f88a1bf56307356294b57b44f2ec70d4d24851c65ff7114532f97114df4891d222c91f6037191bba0f0a69670719a40000e133922a3001b2a146892f959f2fb25c1b487c6c842c58442b4407935bb12540b3c36937fc2c32206963d240e1355be4b27032d344543a5899de1b784b2298e847a99b06e00207541943b99457f88a1bf56307356294b57b2cb55e03800103d3af03b9bf5c94d14851c65ff7115c74ca4831c15fd70d5c54c34811bc5fb7095cd4de2c190b18395c03f3b05496e118755d40510a5b54894711865eb6eb9155791f28c04891d26037194751955ef6f3,
0x10020719a4075a1c073a2006fa1f000a2156294ba1e000073a2083222aa1b1bba0f0dda1d00006fa1f58022aa1b00094ba1e99a6aa7d503f9fa5667734237942cb55e18755d03d55c5bb4a091557948f8ab48b8a84778981f2a0a74d72474971c7356f62c9a0e185a0d0a69673e8a120000dda1d8141bba0f22aa1b000075a1c76403f4114047d7422a1a68d7d05667732cb55e18755d91557e2287910e1a192c9a0e185a0d00022aa1b77f03940c03e99a03d55c56677318755d6aa7d52cb55e91557e185a0d0e1a192c9a0e000229422a1a00207356206f83107560394b58022aa180719a41bba0f0000e1a1957991456e1f28c094a8ad4891d247519547318e36f74722c91f5ed6ef5ef6f3603719339a170a69673e6a110000e122aa1800206f83107560322aa1607356294b57b0719a41bba0f0000e1339a172d344543b7024b26cd26c5bf13540f99d17d6b3420698300a1503800103f3b003b9bf5496e118755d03d3af91557941d16141113e40711440510a06e0021f28c05cd4de]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 12 c_P (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 fn t → 6 ≤ t :=
  size_of_unsat2 4 5 fn rows (by decide) unsat

end PEqualNP.Outside.V_meta_94087__k9_aux.BaseCert

namespace PEqualNP.Outside.V_meta_94087__k9_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (158840149308098751163978488236096847871 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.not, [14]⟩], 15⟩
theorem upper : HasCircuitSize 7 target 9 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 5, 0, 1, 2, 4, 3]
def f0 (x : Fin 7 → Bool) : Bool := (31025745271459414031058307209819586559 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (1681909021314908159 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 5 → Bool) : Bool := (391599959 : ℕ).testBit (tableIndex x)
def f3 (x : Fin 4 → Bool) : Bool := (5975 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 4 f3 5) : False := by
  have hk := PEqualNP.Outside.V_meta_94087__k9_aux.BaseCert.lower 5 h
  omega
theorem lower (h : HasCircuitSize 7 target 8) : False := by
  have h0 := PermInputs.relabel_size order target 8 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 7
    ⟨fun i => (35 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (35 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  have h2 := gate_elim 5 f1 true 6
    ⟨fun i => (3 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h1
  have eq2 : (fun x => f1 (Fin.snoc x true)) = f2 :=
    funext (by decide +kernel)
  rw [eq2] at h2
  have h3 := gate_elim 4 f2 true 5
    ⟨fun i => (14 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h2
  have eq3 : (fun x => f2 (Fin.snoc x true)) = f3 :=
    funext (by decide +kernel)
  rw [eq3] at h3
  exact baseLower h3
end PEqualNP.Outside.V_meta_94087__k9_aux
theorem PEqualNP.Outside.V_meta_94087__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (158840149308098751163978488236096847871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (158840149308098751163978488236096847871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_94087__k9_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_94087__k9_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩

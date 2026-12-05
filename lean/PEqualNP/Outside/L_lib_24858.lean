import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24858
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_direct {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_split_mono {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (h0 : T.testBit 0 = false)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] Tp V)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with hz | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hz g hg)
    obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => hno) (Or.inl h0) correct
    exact excludes hB hm k (by omega) (hTpEq ▸ run)
  · obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
    exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 18374966859414961920
def w1 : Nat := 12297829382473034410
def w2 : Nat := 17361641481138401520
def w3 : Nat := 14757395258967641292
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18446744069414584320
def w6 : Nat := 18446744073709486080
def w7 : Nat := 281470681743360
def w8 : Nat := 225176545447116
def w9 : Nat := 18446518678120772352
def w10 : Nat := 3674993371882992384
def w11 : Nat := 18446687779573189836
def w12 : Nat := 18446742978492890880
def w13 : Nat := 17364456273855836410
def w14 : Nat := 47851476196393130
def w15 : Nat := 12249977906276641280
def w16 : Nat := 723401728380766730
def w17 : Nat := 18446518897164091392
def w18 : Nat := 2459565876494606882
def w19 : Nat := 18085043209519168250
def w20 : Nat := 18226345803934399728
def w21 : Nat := 264913582878960
def w22 : Nat := 14766965554206919918
def w23 : Nat := 3689348814738567936
def w24 : Nat := 18374742559042843392
def w25 : Nat := 17361654726817545468
def w26 : Nat := 17940362863843014904
def w27 : Nat := 18432388630850633676
def w28 : Nat := 18446462603027808000
def w29 : Nat := 14699973487531969536
def w30 : Nat := 187647121205930
def w31 : Nat := 18446518897164104448
def w32 : Nat := 14757395255531667456
def w33 : Nat := 3689348813882916864
def w34 : Nat := 71777214294589440
def w35 : Nat := 280375465148160
def w36 : Nat := 2497847057451721386
def w37 : Nat := 9838263505978427528
def w38 : Nat := 18229723555195321596
def w39 : Nat := 14719114078010526788
def w40 : Nat := 18446744070270235392
def w41 : Nat := 71777214277877760
def w42 : Nat := 14771750698387243008
def w43 : Nat := 18446744073692839680
def w44 : Nat := 18446744073709499136
def w45 : Nat := 18374967735588290508
def w46 : Nat := 18374966855136706560
def w47 : Nat := 4278255360
def w48 : Nat := 3689348814741897216
def w49 : Nat := 57421771435671756
def w50 : Nat := 14771750701826506752
def w51 : Nat := 18374966859414896640
def w52 : Nat := 18374967954631622400
def w53 : Nat := 14771525306237779968
def w54 : Nat := 225395588726784
def w55 : Nat := 12297829379609722880
def w56 : Nat := 2863311530
def w57 : Nat := 768438411859724970
def w58 : Nat := 9847833801217706154
def w59 : Nat := 17940925822386501882
def w60 : Nat := 18446463333172183210
def w61 : Nat := 146932179850101258
def w62 : Nat := 17294086455919964160
def w63 : Nat := 12297652773417781770
def w64 : Nat := 3675218767471719168
def w65 : Nat := 281251638476748
def w66 : Nat := 12297679264776069666
def w67 : Nat := 3435973836
def w68 : Nat := 17316604797659443280
def w69 : Nat := 868082074056920076
def w70 : Nat := 18374686483949879040
def w71 : Nat := 18446649520004508160
def w72 : Nat := 1080880403494997760
def w73 : Nat := 18298404497500732912
def w74 : Nat := 71776119077928960
def w75 : Nat := 15924971278159633664
def w76 : Nat := 18446500132451983906
def w77 : Nat := 3674993590926324480
def w78 : Nat := 144680345676153346
def w79 : Nat := 14757395258967588864
def w80 : Nat := 18446687998616469504
def w81 : Nat := 18446744072850558156
def w82 : Nat := 13889313184910721216
def w83 : Nat := 18374702976624234240
def w84 : Nat := 18446479095702163200
def w85 : Nat := 18446744073692787456
def w86 : Nat := 18446518678120824576
def w87 : Nat := 17294087486712115440
def w88 : Nat := 17207390840222969548
def w89 : Nat := 18446686903399861248
def w90 : Nat := 72001514649944064
def w91 : Nat := 12297829382472990720
def w92 : Nat := 18446463698244403200
def w93 : Nat := 14757395258954271744
def w94 : Nat := 11574427654092267680
def w95 : Nat := 12297641735351828480
def w96 : Nat := 12297791853048793224
def w97 : Nat := 17361376567555522560
def w98 : Nat := 17508573660988502778
def w99 : Nat := 18373277983784500986
def w100 : Nat := 8574984534393648896
def w101 : Nat := 18446499986423095808
def w102 : Nat := 2449995581255328256
def w103 : Nat := 281470681756416
def w104 : Nat := 18446687779573137408
def w105 : Nat := 12297917687000660730
def w106 : Nat := 18374967890207113200
def w107 : Nat := 12297828652328593920
def w108 : Nat := 12288259087233755784
def w109 : Nat := 3732415143318664140
def w110 : Nat := 723392897928004098
def w111 : Nat := 14771750701823216844
def w112 : Nat := 281470681808640
def w113 : Nat := 3689348595698578176
def w114 : Nat := 48115702584504570
def w115 : Nat := 17361429550272098352
def w116 : Nat := 3472328296227680304
def w117 : Nat := 3689292520605548544
def w118 : Nat := 18446727516610621680
def w119 : Nat := 18374779942438196480
def w120 : Nat := 48076068626287854
def w121 : Nat := 17506321826814554866
def w122 : Nat := 17577817561837401072
def w123 : Nat := 14757395259823292364
def w124 : Nat := 225322574335214
def w125 : Nat := 18374967589559402410
def w126 : Nat := 18446650250148904960
def w127 : Nat := 14757395259540303598
def w128 : Nat := 18446500716567536298
def w129 : Nat := 18085047624745549566
def w130 : Nat := 71776338121261056
def w131 : Nat := 18446462603027795148
def w132 : Nat := 14757170082422246604
def w133 : Nat := 18446742978492825600
def w134 : Nat := 1085089346892006144
def w135 : Nat := 14699974363705297920
def w136 : Nat := 18384537154654240546
def w137 : Nat := 12297641735351872170
def w138 : Nat := 18446744069425725610
def w139 : Nat := 18398892593229332480
def w140 : Nat := 17348130476094714048
def w141 : Nat := 14771750482783227084
def w142 : Nat := 18446475848706886668
def w143 : Nat := 17361588498421825728
def w144 : Nat := 17362204439681888498
def w145 : Nat := 15987178197214887936
def w146 : Nat := 2459809817752117794
def w147 : Nat := 6196766167432888320
def w148 : Nat := 720586935663331840
def w149 : Nat := 48132216733696170
def w150 : Nat := 3746770586177568768
def w151 : Nat := 18432107379212222412
def w152 : Nat := 3675218548428439500
def w153 : Nat := 71777218556133120
def w154 : Nat := 12297679264776069632
def w155 : Nat := 14757170082425536512
def w156 : Nat := 18413248040372076424
def w157 : Nat := 9570295239278626
def w158 : Nat := 14757432788391882478
def w159 : Nat := 17216961134889585868
def w160 : Nat := 12259548201515919906
def w161 : Nat := 14757451553103989964
def w162 : Nat := 17365810674613076172
def w163 : Nat := 17294089754454848256
def w164 : Nat := 1152656522572926720
def w165 : Nat := 1081092385900908492
def w166 : Nat := 18446473641093696010
def w167 : Nat := 6196671613727866880
def w168 : Nat := 18229670572478745804
def w169 : Nat := 17216923606038006988
def w170 : Nat := 17510262536618963712
def w171 : Nat := 1085099281151364108
def w172 : Nat := 18446726485818470400
def w173 : Nat := 12249978636421081770
def w174 : Nat := 768437724664957450
def w175 : Nat := 18446612720724707464
def w176 : Nat := 278159262022908
def w177 : Nat := 14757170082422194176
def w178 : Nat := 1085086035472220160
def w179 : Nat := 15996748492454166528
def w180 : Nat := 216176080698999552
def w181 : Nat := 17940362863843145978
def w182 : Nat := 3689573991283962624
def w183 : Nat := 18444773718807347192
def w184 : Nat := 69806859392385272
def w185 : Nat := 18446593444911478528
def w186 : Nat := 18446462749056630818
def w187 : Nat := 18446705595097537792
def w188 : Nat := 2459565876494598144
def w189 : Nat := 12297679264776060928
def w190 : Nat := 262559940800204
def w191 : Nat := 17361654735407480062
def w192 : Nat := 264956532551930
def w193 : Nat := 262705969679564
def w194 : Nat := 18446742978492847360
def w195 : Nat := 17870556004450629632
def w196 : Nat := 12297829382472999424
def w197 : Nat := 1085102592571147008
def w198 : Nat := 3674993371882979328
def w199 : Nat := 18374742559042830336
def w200 : Nat := 17294099650059500544
def w201 : Nat := 1080867209355461376
def w202 : Nat := 18442521936173006844
def w203 : Nat := 67555076758044924
def w204 : Nat := 9838263505978436266
def w205 : Nat := 14699973487531982592
def w206 : Nat := 14771750701826559180
def w207 : Nat := 18446500132452018858
def w208 : Nat := 281251638476544
def w209 : Nat := 18446742978492877824
def w210 : Nat := 18446742978492838656
def w211 : Nat := 18446463333172226730
def w212 : Nat := 281251638463692
def w213 : Nat := 18446463698244468480
def w214 : Nat := 18446650250148948480
def w215 : Nat := 6148839632388034816
def w216 : Nat := 17361429550272098304
def w217 : Nat := 9838263505980655786
def w218 : Nat := 225395588779212
def w219 : Nat := 8608480567731093504
def w220 : Nat := 9838394858963241096
def w221 : Nat := 12250072459981662720
def w222 : Nat := 18398892597513093120
def w223 : Nat := 18422818335600213760
def w224 : Nat := 6124988955990490880
def w225 : Nat := 18374966859426103210
def w226 : Nat := 18374966856562791680
def w227 : Nat := 18446462603027786410
def w228 : Nat := 14700030657841646592
def w229 : Nat := 18432388630850568192
def w230 : Nat := 18446463479201071308
def w231 : Nat := 18389322302273814528
def w232 : Nat := 57702365944086732
def w233 : Nat := 2459565878785256106
def w234 : Nat := 18432388630837264128
def w235 : Nat := 3674993375305596672
def w236 : Nat := 12297829381900372104
def w237 : Nat := 281470681795788
def w238 : Nat := 18374966858559310848
def w239 : Nat := 71777214291247308
def w240 : Nat := 12297829380182385186
def w241 : Nat := 18374966859428331468
def w242 : Nat := 18374966855992357632
def w243 : Nat := 9838263506551089834
def w244 : Nat := 18389322302270537472
def w245 : Nat := 14699973488387620608
def w246 : Nat := 14757394382794312704
def w247 : Nat := 4294967040
def w248 : Nat := 47851479048563370
def w249 : Nat := 18432388629994982604
def w250 : Nat := 12297829382461893120
def w251 : Nat := 12297829379620864170
def w252 : Nat := 12249977906287782570
def w253 : Nat := 18374910784321932288
def w254 : Nat := 71776995251257548
def w255 : Nat := 12297642465496268970
def w256 : Nat := 14757451334060670924
def w257 : Nat := 17216961135462248174
def w258 : Nat := 16195191379033383104
def w259 : Nat := 15996729581713214668
def w260 : Nat := 11529479962335703280
def w261 : Nat := 12250066897999035120
def w262 : Nat := 1085311212017667276
def w263 : Nat := 72001295623376076
def w264 : Nat := 228475080331212
def w265 : Nat := 18446674585433653452
def w266 : Nat := 18446691078108073932
def w267 : Nat := 211982405910732
def w268 : Nat := 12249801984416156160
def w269 : Nat := 47850789001625610
def w270 : Nat := 12249978593471408800
def w271 : Nat := 48027398056878250
def w272 : Nat := 18062525211377072890
def w273 : Nat := 8102099357864587376
def w274 : Nat := 176609055252640
def w275 : Nat := 4919281870686178508
def w276 : Nat := 5787390436101386480
def w277 : Nat := 17361464872083148880
def w278 : Nat := 18446674533894045888
def w279 : Nat := 18378344610675883788
def w280 : Nat := 17578393774649966592
def w281 : Nat := 9982943851654580874
def w282 : Nat := 18446515585744318512
def w283 : Nat := 1084258154755919628
def w284 : Nat := 17307597460963651632
def w285 : Nat := 3472540227093983472
def w286 : Nat := 9838301035402668714
def w287 : Nat := 13889366167627297008
def w288 : Nat := 14973571339666640844
def w289 : Nat := 13892690936171643084
def w290 : Nat := 17365598692207165440
def w291 : Nat := 723578337436019370
def w292 : Nat := 868294004923223244
def w293 : Nat := 14974412466062085324
def w294 : Nat := 13889326430589865164
def w295 : Nat := 18379188984066604800
def w296 : Nat := 17294102948594384640
def w297 : Nat := 48038393173158570
def w298 : Nat := 18432332555757604044
def w299 : Nat := 57646071807790284
def w300 : Nat := 17361640450346250240
def w301 : Nat := 14699974363705298124
def w302 : Nat := 17365863605790044400
def w303 : Nat := 18442521884633399280
def w304 : Nat := 67555025218437360
def w305 : Nat := 18374686483949813760
def w306 : Nat := 18229445395933298688
def w307 : Nat := 18422818335611355050
def w308 : Nat := 70594135487859966
def w309 : Nat := 70369817935872250
def w310 : Nat := 3673304496252531450
def w311 : Nat := 18230567993010487296
def w312 : Nat := 790947974686049022
def w313 : Nat := 18158790778715963136
def w314 : Nat := 18376937214316707584
def w315 : Nat := 17870556004568071936
def w316 : Nat := 18446744073709494784
def w317 : Nat := 244087286398976
def w318 : Nat := 2450239668541727232
def w319 : Nat := 2450014491996332544
def w320 : Nat := 14901512646100307660
def w321 : Nat := 278167851957502
def w322 : Nat := 18230286509494239232
def w323 : Nat := 4244569342
def w324 : Nat := 17364469485175241982
def w325 : Nat := 17364244308629794866
def w326 : Nat := 281470681805050
def w327 : Nat := 14757395259776236798
def w328 : Nat := 14757395255733259268
def w329 : Nat := 17316618008978848852
def w330 : Nat := 14766965554206919884
def w331 : Nat := 17364456273855836400
def w332 : Nat := 14766965408178031854
def w333 : Nat := 17364456230906163450
def w334 : Nat := 14902075604643794638
def w335 : Nat := 12297643977324757514
def w336 : Nat := 146932182679202474
def w337 : Nat := 12297829379643933194
def w338 : Nat := 18446744072277860864
def w339 : Nat := 6149064953530679296
def w340 : Nat := 17361650320181098746
def w341 : Nat := 6148914691236499712
def w342 : Nat := 3689348814741910272
def w343 : Nat := 17361641481138352128
def w344 : Nat := 18374966859414909696
def w345 : Nat := 18374742559042895616
def w346 : Nat := 17721943745063091696
def w347 : Nat := 768429615766700714
def w348 : Nat := 12252792664634337794
def w349 : Nat := 18446465901562626816
def w350 : Nat := 18446744069666243328
def w351 : Nat := 17365876860310781952
def w352 : Nat := 723392900622887594
def w353 : Nat := 12297829379778150914
def w354 : Nat := 18446465914447527936
def w355 : Nat := 18446462603027808204
def w356 : Nat := 17364465069948860666
def w357 : Nat := 17578661999652630768
def w358 : Nat := 217020518514229248
def w359 : Nat := 18446744073709551360
def w360 : Nat := 12297828798357481984
def w361 : Nat := 1085102541031542528
def w362 : Nat := 3689573991287304960
def w363 : Nat := 1095216725760
def w364 : Nat := 17578661999652434928
def w365 : Nat := 225176545394688
def w366 : Nat := 12297679264776104482
def w367 : Nat := 17361654726817542396
def w368 : Nat := 504410854964332288
def w369 : Nat := 18446736347063384312
def w370 : Nat := 273744035641592
def w371 : Nat := 17940362859665948672
def w372 : Nat := 18446744073591650552
def w373 : Nat := 4177066232
def w374 : Nat := 506381209748635648
def w375 : Nat := 280959580700552
def w376 : Nat := 8608480056630015744
def w377 : Nat := 9838394347862163336
def w378 : Nat := 18413248038375557256
def w379 : Nat := 8608480567723325184
def w380 : Nat := 9838263507974946696
def w381 : Nat := 9871759539308103816
def w382 : Nat := 280521494036258
def w383 : Nat := 15987177248027172096
def w384 : Nat := 2459808868564401954
def w385 : Nat := 18384537150946419234
def w386 : Nat := 15987178197200461056
def w387 : Nat := 2459565880202428194
def w388 : Nat := 2521772795535434274
def w389 : Nat := 2459528347070374434
def w390 : Nat := 14757395257813403648
def w391 : Nat := 3689348814453350912
def w392 : Nat := 6196747256691901644
def w393 : Nat := 12250053549240676044
def w394 : Nat := 17207390839068731904
def w395 : Nat := 6196766167144350924
def w396 : Nat := 12249977907430878924
def w397 : Nat := 13489331139474663936
def w398 : Nat := 12249977906276597760
def w399 : Nat := 12249790989299919360
def w400 : Nat := 14766965550768717824
def w401 : Nat := 3438202094
def w402 : Nat := 13891565019084669128
def w403 : Nat := 18230286513738808574
def w404 : Nat := 865830239882972164
def w405 : Nat := 3472891254771167282
def w406 : Nat := 18446727559560294650
def w407 : Nat := 17364456269812858880
def w408 : Nat := 18446744073457561850
def w409 : Nat := 4042977530
def w410 : Nat := 1082287799601725440
def w411 : Nat := 14757395404996529390
def w412 : Nat := 17361641524088074490
def w413 : Nat := 18398836449405684804
def w414 : Nat := 14766965550779859114
def w415 : Nat := 18398892596656393284
def w416 : Nat := 47851479623453934
def w417 : Nat := 3727629994842259626
def w418 : Nat := 47851476196392960
def w419 : Nat := 47850746051952810
def w420 : Nat := 14700011601071763114
def w421 : Nat := 18432201129758315844
def w422 : Nat := 57608834441325294
def w423 : Nat := 3675143635608845226
def w424 : Nat := 14757432784955943594
def w425 : Nat := 18446556425729360964
def w426 : Nat := 187650557144814
def w427 : Nat := 3689498931579890346
def w428 : Nat := 18374967585281190570
def w429 : Nat := 18446556426571633920
def w430 : Nat := 187651399417770
def w431 : Nat := 71964131254643370
def w432 : Nat := 281105609588480
def w433 : Nat := 18446556061516168960
def w434 : Nat := 17197820544402115584
def w435 : Nat := 6144129546477961164
def w436 : Nat := 12316969970097193164
def w437 : Nat := 13522827170807821056
def w438 : Nat := 6148895929387699404
def w439 : Nat := 12297904438458240204
def w440 : Nat := 6148914329027608320
def w441 : Nat := 12297922838098149120
def w442 : Nat := 225176545455854
def w443 : Nat := 280375465148330
def w444 : Nat := 14699973488113544874
def w445 : Nat := 18432388627989550404
def w446 : Nat := 57421774290070254
def w447 : Nat := 3674993374175869866
def w448 : Nat := 18446687776709887044
def w449 : Nat := 225179408723694
def w450 : Nat := 18446742975629579520
def w451 : Nat := 280378328416170
def w452 : Nat := 18446744069996159658
def w453 : Nat := 15948897012544438272
def w454 : Nat := 12150897202622933152
def w455 : Nat := 18446740710750158064
def w456 : Nat := 278107722415344
def w457 : Nat := 18226345799690747904
def w458 : Nat := 18446744073658236144
def w459 : Nat := 4243651824
def w460 : Nat := 220398269723836416
def w461 : Nat := 3746770586160870144
def w462 : Nat := 14771750701809847296
def w463 : Nat := 18446650104120060552
def w464 : Nat := 57421775713927116
def w465 : Nat := 18432388626572378316
def w466 : Nat := 14355442858917888
def w467 : Nat := 18432388849893965772
def w468 : Nat := 18446649666033396258
def w469 : Nat := 18446612866753595562
def w470 : Nat := 12297679118747181568
def w471 : Nat := 150263725852842
def w472 : Nat := 18446518673825857536
def w473 : Nat := 4294914816
def w474 : Nat := 18432388627414659840
def w475 : Nat := 3674937296789975808
def w476 : Nat := 71776999529499852
def w477 : Nat := 18446687779556477952
def w478 : Nat := 18446687775294947532
def w479 : Nat := 18374910784338644172
def w480 : Nat := 18422817751495802658
def w481 : Nat := 6125138486719732992
def w482 : Nat := 18446744072277860898
def w483 : Nat := 6149064807501791232
def w484 : Nat := 11574436484545030312
def w485 : Nat := 17361654722775220224
def w486 : Nat := 18446744073456909564
def w487 : Nat := 4042325244
def w488 : Nat := 1085089346639364096
def w489 : Nat := 12249978490392193672
def w490 : Nat := 18374967731310034944
def w491 : Nat := 4278255564
def w492 : Nat := 48001009777805482
def w493 : Nat := 18374967731310087372
def w494 : Nat := 18446518897147392768
def w495 : Nat := 225180823650252
def w496 : Nat := 72001514649996492
def w497 : Nat := 3689348599134551808
def w498 : Nat := 14757451330624749312
def w499 : Nat := 18446650250148939912
def w500 : Nat := 18446742977633897472
def w501 : Nat := 18446463697385423052
def w502 : Nat := 18446463698244403404
def w503 : Nat := 18446650250148913698
def w504 : Nat := 280375465148364
def w505 : Nat := 18446742975056917248
def w506 : Nat := 280378901069772
def w507 : Nat := 18446612720724716202
def w508 : Nat := 280594508480256
def w509 : Nat := 18446686903399874304
def w510 : Nat := 150117696973482
def w511 : Nat := 18446743197536222976
def w512 : Nat := 224300372131584
def w513 : Nat := 14757394383653306112
def w514 : Nat := 3689573114255048448
def w515 : Nat := 18446744070273577728
def w516 : Nat := 14757395474574999552
def w517 : Nat := 18446650250148905130
def w518 : Nat := 225176545460172
def w519 : Nat := 12297641735351872000
def w520 : Nat := 187647121162410
def w521 : Nat := 14757170082422246400
def w522 : Nat := 18446687779573202892
def w523 : Nat := 225176545394892
def w524 : Nat := 3689292520605561600
def w525 : Nat := 18446649520004508330
def w526 : Nat := 17216961135462239436
def w527 : Nat := 18422818335611354880
def w528 : Nat := 6124988953138364160
def w529 : Nat := 2459565876494641834
def w530 : Nat := 18432388630850633472
def w531 : Nat := 3674993371883044608
def w532 : Nat := 18389322302273879808
def w533 : Nat := 47851476196436650
def w534 : Nat := 18432388630850620620
def w535 : Nat := 12249977906276641450
def w536 : Nat := 17216923606038015726
def w537 : Nat := 18422817605466914730
def w538 : Nat := 6125175870115042560
def w539 : Nat := 9838301035402659976
def w540 : Nat := 14700029562624986112
def w541 : Nat := 57421990479003852
def w542 : Nat := 2459715994191536674
def w543 : Nat := 18432387754677305292
def w544 : Nat := 3675217672255058688
def w545 : Nat := 12249978636421081600
def w546 : Nat := 48038393173115050
def w547 : Nat := 18432332555757617100
def w548 : Nat := 37529424241186
def w549 : Nat := 18446744069987246626
def w550 : Nat := 15987178193492639744
def w551 : Nat := 4957412933946328268
def w552 : Nat := 186916976765440
def w553 : Nat := 18446744072266754560
def w554 : Nat := 6196766165990113280
def w555 : Nat := 730144440490
def w556 : Nat := 14757245141270676548
def w557 : Nat := 18446744069414628010
def w558 : Nat := 18446556422293422080
def w559 : Nat := 18446743854666219468
def w560 : Nat := 18432388626559008768
def w561 : Nat := 4291624908
def w562 : Nat := 56075093029632
def w563 : Nat := 18446687775278235648
def w564 : Nat := 4294954188
def w565 : Nat := 18446742974197923840
def w566 : Nat := 14757170958595522764
def w567 : Nat := 18446744069414649600
def w568 : Nat := 18446463693949501440

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 623758066183571624
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32,128,2048]
def s1_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 4095 4 12 4096 68736258049 281474976710655 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3093457196460944110
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s2_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 777445748555516618
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,64,128,512,2048]
def s3_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12306273760625339080
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s4_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3386195639074172670
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s5_QM : List Nat := [1,256,4096,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[2,0,3,1]]
def s5_d_3 : List (List Nat) := [[w3,w257,w2,w0],[w1,w3,w62,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 4 [12816]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 768649646941326024
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (11574427654092267680,3,[1,4,3],false) := mkSlice (w := 5) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (2459565876494606882,3,[4,3,2],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,4,3,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (12297829382473034410,5,[1,4,3,2],false) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (281470681808895,4,[1,0,3,2],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_9 : SliceProp true s7_R s7_T (280375465148160,3,[1,0,2],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_10 : SliceProp true s7_R s7_T (17361641481138401520,4,[1,0,4,3],false) := mkSlice (w := 4) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_11 : SliceProp true s7_R s7_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(11574427654092267680,3,[1,4,3],false),(2459565876494606882,3,[4,3,2],false),(14699973487531969536,3,[0,2,4],false),(3689348814741910323,4,[0,4,3,2],false),(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(71777214294589695,4,[0,1,2,4],false),(12297829382473034410,5,[1,4,3,2],false),(281470681808895,4,[1,0,3,2],false),(280375465148160,3,[1,0,2],false),(17361641481138401520,4,[1,0,4,3],false),(67555025218437360,3,[0,1,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_11
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(7,[(1,0,1)]),(10,[]),(11,[]),(7,[(0,2,3)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,6,7,9,11,14,15,17,21,23,25,27],[1,2,4,5,8,10,12,13,16,20,22,24,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,64,128,512,2048,16384,32768,131072,2097152,8388608,33554432,134217728]
def s7_QM : List Nat := [2,4,16,32,256,1024,4096,8192,65536,1048576,4194304,16777216,67108864,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 14 14 65535 12 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[3,7,4,6,11,1,8,5,2,0,9,12,14,10,17,18],[20,23,19,21,22,24,25,62,15,16,26,29,52,54,97,27],[38,39,13,28,30,32,40,42,43,45,48,49,58,61,96,31],[33,34,35,36,37,41,44,47,53,55,56,59,64,65,67,68],[69,70,71,75,78,79,81,82,83,90,94,98,99,106,46,50],[51,57,63,66,73,74,77,84,85,87,88,89,91,92,93,100],[101,102,103,104,105,107,60,72,76,80,86,95,108,109,118,119],[120,121,122,123,124,127,131,132,138,139,143,152,153,110,111,112],[113,114,115,116,117,125,126,128,129,130,133,134,135,136,137,140],[141,142,144,145,146,147,148,149,150,151,154,155,156,157,158,159],[160,161,162,163,164,165,166,167,168]]
def s7_d_2 : List (List Nat) := [[w114,w16,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 1 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w21,w14,w16,w11],[w114,w16,w3,w4],[w114,w1,w2,w11],[w57,w82,w27,w4],[w21,w57,w0,w11],[w21,w1,w162,w0],[w105,w2,w83,w11],[w21,w1,w163,w11],[w8,w57,w2,w12],[w8,w164,w1,w2],[w74,w165,w1,w2],[w21,w57,w3,w12],[w1,w3,w87,w84]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 1) (nx := s7_x_2) (decHints s7_P 2 [3611]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 13 = s7_d_3.length := rfl
def s7_d_4_0 : List (List Nat) := [[w63,w3,w2,w0,w4],[w21,w94,w1,w0,w11],[w1,w2,w0,w166,w11],[w14,w57,w3,w2,w4],[w14,w16,w3,w68,w4],[w14,w16,w2,w4,w11],[w8,w14,w16,w2,w4],[w21,w14,w16,w3,w4],[w8,w16,w95,w2,w0],[w21,w16,w95,w3,w0],[w21,w16,w1,w0,w11],[w8,w1,w2,w0,w71],[w15,w1,w3,w140,w4],[w8,w15,w1,w2,w12],[w8,w74,w15,w1,w2],[w15,w1,w141,w2,w4],[w15,w1,w3,w87,w4],[w15,w1,w3,w258,w4],[w8,w15,w1,w2,w71],[w15,w1,w259,w2,w4],[w260,w15,w1,w3,w4],[w8,w167,w15,w1,w2],[w15,w96,w3,w2,w4],[w15,w96,w2,w4,w11],[w15,w1,w97,w2,w11],[w21,w15,w1,w2,w11],[w15,w1,w2,w168,w4],[w261,w1,w3,w2,w4],[w15,w63,w3,w2,w4],[w57,w3,w68,w0,w4],[w14,w57,w3,w68,w4],[w21,w14,w1,w2,w11],[w114,w1,w3,w2,w4],[w14,w63,w3,w2,w4],[w21,w1,w169,w2,w0],[w1,w82,w62,w27,w4],[w57,w82,w3,w0,w4],[w1,w2,w170,w4,w11],[w1,w2,w0,w142,w11],[w57,w3,w2,w27,w4],[w8,w1,w2,w0,w9],[w1,w2,w24,w4,w11],[w1,w115,w2,w0,w11],[w57,w2,w0,w4,w11],[w21,w1,w62,w0,w11],[w1,w2,w0,w84,w11],[w1,w2,w162,w0,w4],[w21,w72,w1,w0,w11],[w21,w1,w2,w0,w11],[w262,w1,w2,w0,w11],[w63,w2,w0,w4,w11],[w1,w2,w83,w4,w11],[w21,w105,w2,w0,w11],[w21,w63,w2,w0,w11],[w21,w1,w2,w106,w11],[w21,w1,w2,w83,w11],[w21,w1,w143,w0,w11],[w21,w171,w1,w0,w11],[w1,w163,w2,w4,w11],[w1,w115,w2,w45,w4],[w8,w1,w2,w24,w12],[w8,w74,w1,w2,w24],[w8,w1,w2,w24,w9],[w8,w57,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 13) (nx := s7_x_3) (decHints s7_P 26 [2011865836657947065,8884277741939846107,2736184268381051]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w8,w1,w2,w0,w172],[w8,w1,w62,w2,w12],[w165,w1,w2,w0,w4],[w8,w1,w2,w0,w84],[w8,w74,w72,w1,w2],[w8,w63,w2,w0,w4],[w8,w1,w2,w83,w4],[w8,w107,w1,w2,w0],[w8,w263,w1,w2,w0],[w8,w173,w1,w2,w0],[w21,w57,w3,w0,w4],[w57,w3,w2,w4,w12],[w21,w1,w3,w62,w12],[w164,w1,w3,w2,w4],[w264,w1,w2,w0,w4],[w1,w2,w0,w4,w265],[w74,w1,w3,w2,w84],[w1,w2,w0,w84,w266],[w267,w1,w2,w0,w84],[w72,w1,w3,w87,w4],[w105,w3,w2,w106,w4],[w105,w3,w2,w83,w4],[w63,w3,w2,w106,w4],[w63,w3,w2,w83,w4],[w268,w63,w3,w2,w4],[w269,w63,w3,w2,w4],[w270,w1,w3,w2,w4],[w271,w1,w3,w2,w4],[w21,w1,w141,w2,w0],[w174,w3,w2,w0,w4],[w3,w87,w272,w0,w4],[w174,w3,w87,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 13) (nx := s7_x_3) (decHints s7_P 17 [13020443546844097435,6628049291602278843]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4 : List (List Nat) := (s7_d_4_0 ++ s7_d_4_1)
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append s7_l_4_0 s7_l_4_1)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 96 = s7_d_4.length := by decide +kernel
def s7_d_5_0 : List (List Nat) := [[w273,w1,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w175],[w116,w37,w1,w2,w0,w4],[w37,w1,w2,w0,w4,w11],[w274,w1,w3,w2,w0,w4],[w94,w1,w2,w0,w4,w11],[w8,w94,w1,w2,w0,w4],[w21,w94,w1,w3,w0,w4],[w1,w3,w2,w0,w4,w166],[w14,w16,w3,w2,w4],[w16,w95,w3,w2,w0,w4],[w16,w1,w2,w0,w4,w11],[w8,w16,w1,w2,w0,w4],[w21,w16,w1,w3,w0,w4],[w1,w3,w2,w0,w4,w71],[w14,w15,w3,w2,w4],[w15,w1,w3,w2,w27,w4],[w15,w1,w2,w0,w4,w11],[w8,w15,w1,w2,w0,w4],[w15,w1,w3,w2,w4,w12],[w74,w15,w1,w3,w2,w4],[w15,w1,w3,w88,w2,w4],[w15,w1,w3,w2,w4,w71],[w167,w15,w1,w3,w2,w4],[w116,w15,w1,w3,w2,w4],[w15,w1,w3,w2,w4,w11],[w15,w1,w2,w4,w11],[w8,w15,w1,w2,w4],[w117,w15,w1,w3,w2,w4],[w15,w1,w3,w97,w2,w4],[w21,w15,w1,w3,w2,w4],[w1,w3,w13,w0,w4],[w1,w3,w68,w2,w0,w4],[w1,w3,w68,w0,w4],[w14,w1,w3,w62,w2,w4],[w14,w1,w3,w13,w4],[w14,w1,w3,w68,w2,w4],[w14,w1,w3,w68,w4],[w14,w1,w2,w4,w11],[w8,w14,w1,w2,w4],[w21,w14,w1,w3,w2,w4],[w1,w169,w2,w0,w4],[w275,w1,w2,w0,w4],[w276,w1,w3,w2,w0,w4],[w8,w95,w1,w2,w0],[w21,w95,w1,w3,w2,w0],[w1,w3,w277,w2,w0,w4],[w30,w1,w2,w0,w4,w11],[w30,w8,w1,w2,w0,w4],[w30,w8,w1,w2,w0],[w30,w1,w3,w97,w2,w0],[w30,w21,w1,w3,w2,w0],[w1,w3,w2,w0,w4,w278],[w1,w82,w2,w0,w27,w4],[w1,w82,w2,w0,w4,w11],[w1,w82,w3,w62,w0,w4],[w72,w1,w82,w3,w0,w4],[w8,w1,w2,w38,w0,w4],[w176,w1,w3,w2,w0,w4],[w1,w3,w2,w279,w4],[w1,w3,w2,w170,w4],[w1,w3,w2,w0,w4,w142],[w1,w3,w2,w0,w142],[w1,w3,w2,w280,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 96) (nx := s7_x_4) (decHints s7_P 266 [4517600472814000928,10788290792233972663,13454423534031543179,8147499545808017845,14180264817427383191,12435802832254321864,11351412528923907421,15764184959917251627,14705287820482884951,12930030125814413676,10928133444437326096,9361197569985418407,8681942514274507162,2198522602983291543,9990576265503603499,14464666395584322392,5773632065402733246,11193280594162446773,6378894045179003221,2365025254458392910,2257225939009479536,12690088584999345157,415040]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w69,w1,w2,w0,w4,w11],[w281,w1,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w282],[w8,w116,w1,w2,w0,w4],[w108,w1,w3,w2,w0,w4],[w1,w3,w62,w2,w27,w4],[w1,w3,w140,w2,w0,w4],[w1,w3,w140,w0,w4],[w283,w1,w3,w0,w4],[w1,w3,w284,w2,w0,w4],[w58,w1,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w9],[w1,w3,w2,w0,w9],[w1,w3,w53,w2,w0],[w8,w10,w1,w2,w0,w4],[w8,w1,w2,w0,w4],[w285,w1,w3,w2,w0,w4],[w96,w1,w3,w2,w0,w4],[w8,w1,w2,w0,w4,w11],[w8,w1,w2,w0,w11],[w1,w3,w97,w2,w0,w11],[w21,w1,w3,w2,w0,w11],[w1,w3,w143,w2,w0,w4],[w96,w1,w2,w0,w4,w11],[w1,w62,w2,w0,w4,w11],[w72,w1,w2,w0,w4,w11],[w1,w97,w2,w0,w11],[w1,w2,w0,w4,w11,w118],[w21,w1,w2,w0,w4,w11],[w21,w1,w2,w0,w11],[w1,w143,w2,w0,w4,w11],[w171,w1,w2,w0,w4,w11],[w1,w3,w115,w2,w0,w4],[w1,w3,w2,w45,w4],[w1,w3,w2,w24,w4],[w8,w1,w2,w25,w0,w4],[w8,w1,w115,w2,w0,w4],[w8,w1,w2,w45,w4],[w8,w1,w2,w24,w0,w4],[w8,w1,w2,w24,w4],[w1,w2,w0,w4,w11],[w8,w1,w62,w2,w0,w4],[w8,w72,w1,w2,w0,w4],[w8,w1,w2,w0,w4,w118],[w8,w21,w1,w2,w0,w4],[w8,w1,w2,w0,w12],[w8,w74,w1,w2,w0],[w286,w1,w3,w2,w0,w4],[w1,w287,w3,w2,w0,w4],[w21,w117,w1,w3,w2,w0],[w57,w1,w3,w2,w0,w4],[w57,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w172],[w21,w1,w3,w62,w0,w4],[w1,w3,w62,w2,w4,w12],[w1,w288,w2,w0,w4],[w1,w289,w2,w0,w4],[w1,w3,w2,w0,w4,w84],[w1,w3,w2,w0,w84],[w1,w3,w2,w290,w0],[w21,w72,w1,w3,w0,w4],[w74,w72,w1,w3,w2,w4],[w291,w1,w3,w2,w0,w4],[w1,w2,w168,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 96) (nx := s7_x_4) (decHints s7_P 302 [15985271801493869048,13413851523803773760,13993391062622810480,1737735852800050,15054835970652595538,15132103691518214159,3397404007577103193,13598372151649747675,7138066828520591602,7830593290504192246,1082676962548063724,8501959434192039814,3525477740315177088,16537394380378313203,580860955637353121,9419296019321318666,11598617298575822006,1106966382832979503,17891723979065663405,1118848697579403473,13905014243799736168,4268779899852625867,4157374545081185311,17833287997882048267,1367421942387121649,4049934735116942863,1094422052891276021,4543908014901400383,9493921361531651689,2799425355535]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_2 : List (List Nat) := [[w292,w1,w2,w0,w4],[w21,w1,w3,w2,w0,w4],[w21,w105,w3,w2,w0,w4],[w21,w63,w3,w2,w0,w4],[w63,w1,w3,w2,w0,w4],[w63,w3,w2,w0,w4],[w21,w1,w3,w2,w106,w4],[w1,w3,w2,w106,w4],[w21,w1,w3,w2,w83,w4],[w1,w3,w2,w83,w4],[w21,w1,w3,w2,w0,w12],[w21,w74,w1,w3,w2,w0],[w1,w293,w2,w0,w4],[w1,w294,w2,w0,w4],[w1,w3,w2,w295,w4],[w1,w3,w296,w2,w4],[w297,w1,w3,w2,w0,w4],[w1,w2,w0,w298,w4],[w299,w1,w2,w0,w4],[w107,w1,w3,w2,w0,w4],[w1,w3,w300,w2,w0,w4],[w173,w1,w3,w2,w0,w4],[w1,w141,w2,w0,w4],[w1,w301,w2,w0,w4],[w1,w3,w302,w0,w4],[w1,w3,w87,w2,w0,w4],[w1,w3,w87,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_2 : LevelN true s7_T 5 s7_d_5_2 := levelStep_fast (nl := 96) (nx := s7_x_4) (decHints s7_P 139 [8192446116189446144,17402455550615207091,3444634085122977602,4823390183171781366,17374737452873236723,17442216588069631826,2996056983443092417,7580761483385328704,3832598467938817606,2481710029130037011,7383935265039054338,2589920789652500804,113509382256540]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5 : List (List Nat) := (s7_d_5_0 ++ (s7_d_5_1 ++ s7_d_5_2))
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append s7_l_5_0 (LevelN_append s7_l_5_1 s7_l_5_2))
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 155 = s7_d_5.length := by decide +kernel
def s7_d_6_0 : List (List Nat) := [[w37,w1,w3,w2,w0,w4],[w18,w1,w3,w2,w0,w4],[w94,w1,w3,w2,w0,w4],[w16,w1,w3,w2,w0,w4],[w15,w1,w3,w2,w0,w4],[w15,w1,w3,w2,w4],[w14,w1,w3,w2,w0,w4],[w14,w1,w3,w2,w4],[w95,w1,w3,w2,w0,w4],[w30,w1,w3,w2,w0,w4],[w1,w82,w3,w2,w0,w4],[w1,w3,w2,w38,w0,w4],[w69,w1,w3,w2,w0,w4],[w116,w1,w3,w2,w0,w4],[w1,w29,w3,w2,w0,w4],[w1,w3,w2,w0,w27,w4],[w49,w1,w3,w2,w0,w4],[w10,w1,w3,w2,w0,w4],[w1,w177,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w11],[w1,w2,w0,w4,w11],[w8,w1,w3,w2,w0,w4],[w8,w1,w2,w0,w4],[w117,w1,w3,w2,w0,w4],[w1,w3,w62,w2,w0,w4],[w1,w3,w2,w0,w303,w4],[w304,w1,w3,w2,w0,w4],[w72,w1,w3,w2,w0,w4],[w1,w3,w97,w2,w0,w4],[w1,w3,w2,w0,w4,w118],[w21,w1,w3,w2,w0,w4],[w178,w1,w3,w2,w0,w4],[w1,w3,w2,w305,w0,w4],[w1,w3,w2,w0,w4,w12],[w35,w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 155) (nx := s7_x_5) (decHints s7_P 1113 [15781465223069700368,1153975592946766176,1180596428944327185,8291410725768930606,13065242965223118391,8363468319810622903,13164219490932208692,2450297692907848986,1231233958588138544,13347196857688985795,4022577315118961456,6476630606519941429,15910282193281571929,5675792281405463513,1202856542740492791,8645970684382613699,15669562905435023273,13105940727701184368,10220106289184583190,15015824855094865050,12326655057819812975,6921858725491859937,3995734056601920001,8213639026655191521,13035900323819791,18120509706235936,1828730893553828623,3460751460722055442,1426078441824882,17296671610041757698,384032058546925440,11597070584505234432,16961368676487004194,1202727741743465922,6953593559861711637,17375381007079309360,2268986975220597296,8791293594933468972,16280583023048534566,589972102910615584,2306039006337560850,590305124888281842,5859473627638866690,8138268685181650277,3108112010708000816,10444481890210805868,17447574139178222210,514030629230288641,14450860238719596464,3108137910112314033,17955714234351912495,9665835449878982433,1226038131237726314,238532460491833349,17302355144440303408,4395551653197049968,17317730694885564476,4437444551175544932,6546762691601710908,4568655305102482906,11990622231464245924,2496385155564218431,13835945547177141055,5697919548487901324,148552250256346940,4897153584103903474,811549961504375923,144468782327528255,11846449744899689090,13205736091577684340,13201250798835644016,6846649350463492416,7224441300152697920,4571985269069792095,17396911942865732677,6194173594724843845,7379200079332532064,10854913445245435711,145873938281503124,17579594651539882162,17969228308658123956,14265070401712431269,13640430499430389239,3396260710012948268,4930667209270719482,6855614502479529206,4906380553368831023,1397316991842526963,8011981747130667887,2175436580488362533,9806331381596501559,5739771694290583464,3690549494345398000,8300990925667174929,6816930179747]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_1 : List (List Nat) := [[w74,w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 155) (nx := s7_x_5) (decHints s7_P 41 [17326076684461863191,15491379365324027814,10661856951084594039,109345924113399]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6 : List (List Nat) := (s7_d_6_0 ++ s7_d_6_1)
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := (LevelN_append s7_l_6_0 s7_l_6_1)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 36 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 36) (nx := s7_x_6) (decHints s7_P 44 [8884216344793166107,13522927258177156529,6749855274142289147,12519000209219222893,16126496499776216268,0]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 776882790012029640
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3]]
def s8_d_3 : List (List Nat) := [[w49,w1,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 48128544536722600
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,5,10,12,17],[1,2,4,8,16,25,26,28])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32,1024,4096,131072]
def s9_QM : List Nat := [2,4,16,256,65536,33554432,67108864,268435456]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 255 5 8 256 4311810305 1099511627775 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2272]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 3035511086827720
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
def s10_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[3,6,11,14,17,19],[1,2,4,9,10,16,21,22,25,27])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,2048,16384,131072,524288]
def s10_QM : List Nat := [2,4,16,512,1024,65536,2097152,4194304,33554432,134217728]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2016]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 48128553126657194
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,5,11,12,13,19],[0,2,9,18,27,29])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,32,2048,4096,8192,524288]
def s11_QM : List Nat := [1,4,512,262144,134217728,536870912]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 6 6 64 1090785345 68719476735 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 17213583375611391712
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,4,[3,0,4,1],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,4,[3,0,4,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[5,6,9,17,27],[0,1,4,8,18,19])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,512,131072,134217728]
def s12_QM : List Nat := [1,2,16,256,262144,524288]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 5 6 64 17043521 1073741823 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 12465028069888666876
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s13_QM : List Nat := [1,2,256,512,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 3026723583738058
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[4,3,2,1],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,7,19],[0,2,5,9,11,18,23,27])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,128,524288]
def s14_QM : List Nat := [1,4,32,512,2048,262144,8388608,134217728]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 3 8 256 65793 16777215 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 9996454856698268346
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,3,4,5,7,9,11,15],[0,2,6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,128,512,2048,32768]
def s15_QM : List Nat := [1,4,64,256,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 264027556895392682
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,128,256,512]
def s16_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9845019008500271264
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [32,128,2048,32768]
def s17_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 1080317444951510782
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s18_QM : List Nat := [1,256,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 646839366466537722
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,2048]
def s19_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 255578909545594794
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (1229782938247303441,3,[3,4,2],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (6148914691236517205,4,[3,1,2,4],false) := mkSlice (w := 0) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (71776119077928960,3,[2,1,0],true) := mkSlice (w := 16) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (361700864190383365,3,[3,4,1],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,3,4,2],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (1085102592571150095,5,[0,3,4,1],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (18446462603027742720,4,[3,2,1,0],true) := mkSlice (w := 16) s20_B s13_B s13_L (by decide +kernel)
def s20_Z : List SliceD := [(868082074056920076,3,[0,3,4],false),(14355442858917939,3,[0,4,2],false),(71777214294589695,4,[0,1,4,2],false),(1229782938247303441,3,[3,4,2],false),(12297641735351828480,3,[3,2,1],true),(6148914691236517205,4,[3,1,2,4],false),(12297829382473034410,4,[4,3,2,1],true),(71776119077928960,3,[2,1,0],true),(361700864190383365,3,[3,4,1],false),(3689348814741910323,4,[0,3,4,2],false),(1085102592571150095,5,[0,3,4,1],false),(17361641481138401520,4,[0,1,3,4],false),(18446462603027742720,4,[3,2,1,0],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_12
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,5,8,11,13,16,17,19,23,25],[0,2,4,18,20,21,22,26,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,32,256,2048,8192,65536,131072,524288,8388608,33554432]
def s20_QM : List Nat := [1,4,16,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 13 13 4095 10 12 4096 (ofL [281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[10,9,0,4,12,5,3,6,2,7,1,13,11,8,14,15],[16,17,18]]
def s20_d_4 : List (List Nat) := [[w1,w3,w306,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [2]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w3,w2,w0,w307,w4],[w14,w3,w2,w0,w4],[w1,w3,w38,w0,w4],[w1,w177,w2,w0,w4],[w117,w1,w2,w0,w4],[w178,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 1) (nx := s20_x_4) (decHints s20_P 59 [7378958346539460778,2382967609734959801,3324575996184828683,5273717028912665361,4]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 6 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 6) (nx := s20_x_5) (decHints s20_P 39 [6285706453208561013,12790540700671280983,685822262786072901]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 9851774511022115000
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,128,2048,32768]
def s21_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12609708415564820222
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s22_QM : List Nat := [1,256,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 15 12 4 16 18764998447377 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 9847886569185917096
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (280375465148160,3,[0,2,1],false) := mkSlice (w := 8) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(17294086455919964160,3,[4,1,0],true),(18374966859414961920,4,[0,1,2,4],false),(3472328296227680304,3,[0,3,4],false),(281470681808895,4,[0,2,3,1],false),(17361641481138401520,4,[0,1,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(280375465148160,3,[0,2,1],false),(12297829382473034410,4,[1,2,4,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(2,1,3)]),(6,[]),(5,[]),(7,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,5,12,13,15,17,21,27,31],[1,2,4,8,9,14,16,25,28,29])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,32,4096,8192,32768,131072,2097152,134217728,2147483648]
def s23_QM : List Nat := [2,4,16,256,512,16384,65536,33554432,268435456,536870912]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 9 9 1023 9 10 1024 (ofL [1127000493261825,1049601]) (ofL [1152921504606846975,1073741823]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[7,4,3,8,1,0,2,5,10,9,6,11,12,13,14]]
def s23_d_4 : List (List Nat) := [[w1,w3,w2,w119,w4],[w30,w21,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [5]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w94,w1,w3,w2,w0,w4],[w15,w1,w3,w2,w0,w4],[w30,w1,w3,w2,w0,w4],[w1,w3,w0,w4,w118],[w21,w1,w3,w2,w0,w4],[w21,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 28 [1234291026137868436,40851489296759]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 6 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 6) (nx := s23_x_5) (decHints s23_P 30 [3509187307520627168,12876267566016761824,4866579]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 38545201186795688
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[3,5,12,23],[1,2,4,11,21,28])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,32,4096,8388608]
def s24_QM : List Nat := [2,4,16,2048,2097152,268435456]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 4 6 64 266305 16777215 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 211109453807616750
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,32,64,128,512]
def s25_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w1,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 202375002154007294
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (71777214294589695,4,[1,0,2,4],false) := mkSlice (w := 0) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,4,[4,3,2,1],true),(1085102592571150095,4,[0,1,4,3],false),(71777214294589695,4,[1,0,2,4],false),(18374966859414961920,4,[0,2,1,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[1,2,4,11,14,19,22,25],[0,10,20,24,27,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,16,2048,16384,524288,4194304,33554432]
def s26_QM : List Nat := [1,1024,1048576,16777216,134217728,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 4 4 127 8 7 128 567382630219905 72057594037927935 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,3]]
def s26_d_5 : List (List Nat) := [[w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 4 [12816]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 214711522620473856
def s27_R : List Nat := [0,1,2,3,4,5]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,1,9),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,8,[0,5,1,3,4],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3689348814741910323,6,[0,4,5,2,3],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (4294967295,6,[0,4,2,1,3],false) := mkSlice (w := 0) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (14757395258967641292,5,[5,0,2,4,3],false) := mkSlice (w := 2) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (71777214294589695,5,[5,4,0,2,1],false) := mkSlice (w := 0) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (18374966859414961920,5,[0,5,1,2,4],false) := mkSlice (w := 8) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (12297829382473034410,7,[5,1,2,4,3],false) := mkSlice (w := 1) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (281470681808895,7,[5,1,0,3,2],false) := mkSlice (w := 0) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (6148914691236517205,5,[5,1,2,4,3],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (18446744069414584320,6,[0,1,2,4,3],false) := mkSlice (w := 32) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,8,[0,5,1,3,4],false),(3689348814741910323,6,[0,4,5,2,3],false),(4294967295,6,[0,4,2,1,3],false),(14757395258967641292,5,[5,0,2,4,3],false),(71777214294589695,5,[5,4,0,2,1],false),(18374966859414961920,5,[0,5,1,2,4],false),(12297829382473034410,7,[5,1,2,4,3],false),(281470681808895,7,[5,1,0,3,2],false),(6148914691236517205,5,[5,1,2,4,3],false),(18446744069414584320,6,[0,1,2,4,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3),(3,5,0)]),(1,[(2,0,3),(1,1,2)]),(1,[(1,1,2)]),(2,[(0,0,3),(1,5,2)]),(3,[(1,1,2)]),(4,[(1,2,3)]),(5,[(2,1,4)]),(6,[(3,2,4),(1,5,1)]),(6,[(3,2,4),(1,0,3)]),(6,[(2,0,3),(3,2,4)]),(2,[(0,3,4),(3,5,0)]),(1,[(1,0,3),(1,1,2)]),(2,[(0,3,4),(1,5,2)]),(7,[(3,1,3),(3,5,0)]),(7,[(3,1,3),(1,5,0)]),(1,[(1,1,2),(2,5,4)]),(2,[(2,1,4),(3,3,4)]),(5,[(2,1,4),(2,0,3)]),(8,[]),(1,[(2,0,3)]),(0,[(0,0,2)]),(0,[(1,2,4),(0,0,2)]),(1,[]),(7,[(0,1,2),(1,5,4)]),(0,[(2,1,2),(0,0,2)]),(0,[(0,0,2),(3,5,3)]),(1,[(1,1,4)]),(1,[(1,2,4)]),(1,[(2,2,4)]),(0,[(1,1,4),(0,0,2)]),(1,[(3,1,2)]),(0,[(2,1,4),(0,0,2)]),(7,[(0,1,2),(1,5,3)]),(7,[]),(7,[(0,1,2),(3,5,3)]),(2,[(0,0,3)]),(3,[]),(6,[(2,0,1),(1,5,3)]),(0,[(2,1,4),(1,3,4)]),(9,[]),(0,[(1,1,3),(2,5,2)]),(0,[(3,1,3),(1,5,4)]),(0,[(2,1,4),(1,1,4)]),(6,[]),(6,[(2,0,3)]),(2,[]),(6,[(3,1,4),(1,5,3)]),(6,[(3,1,4)]),(0,[(2,0,3),(2,5,2)]),(7,[(2,2,3),(1,5,1)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(6,[(0,1,4)]),(6,[(0,1,4),(1,5,2)]),(4,[]),(7,[(3,1,2)]),(6,[(2,1,3),(1,0,3)]),(6,[(3,2,4)]),(0,[(2,0,2),(2,0,3)]),(6,[(1,0,3),(0,1,3)]),(7,[(0,1,2)]),(2,[(2,0,3)]),(7,[(3,1,2),(2,0,1)]),(0,[(2,0,3)]),(5,[]),(0,[(0,0,3),(2,0,3)]),(6,[(2,0,3),(1,3,4)]),(7,[(3,2,3)]),(6,[(3,1,4),(3,2,4)]),(0,[(2,0,3),(1,5,2)]),(0,[]),(6,[(3,1,4),(1,0,3)]),(6,[(2,0,3),(3,1,4)]),(6,[(0,1,4),(3,2,4)]),(0,[(2,0,3),(3,5,2)]),(7,[(2,2,3),(3,5,1)]),(6,[(0,1,4),(1,0,3)]),(6,[(2,0,3),(0,1,4)]),(7,[(2,2,3),(1,5,4)]),(0,[(2,0,3),(0,2,3)]),(0,[(2,0,3),(3,2,3)]),(6,[(1,1,2),(3,5,4)]),(0,[(2,0,3),(0,3,4)]),(0,[(2,0,3),(0,1,3)]),(0,[(2,0,3),(3,1,3)]),(0,[(1,1,4),(2,0,3)]),(0,[(2,1,4),(2,0,3)]),(6,[(3,3,4),(1,0,3)]),(6,[(1,3,4),(2,5,1)]),(0,[(2,0,3),(2,5,4)]),(0,[(0,2,3)]),(0,[(3,2,3),(1,5,4)]),(0,[(3,2,3),(1,5,1)]),(0,[(3,2,3),(3,5,1)]),(0,[(2,2,4),(3,5,3)]),(0,[(2,2,4),(1,1,4)]),(0,[(2,1,2),(1,5,4)]),(2,[(1,1,4)]),(7,[(3,1,3)]),(9,[(2,1,3)]),(7,[(0,1,3),(3,5,2)]),(6,[(1,1,2)]),(6,[(3,1,2)]),(1,[(1,0,3)]),(0,[(0,2,3),(1,0,2)]),(7,[(0,1,3),(1,5,4)]),(0,[(0,2,3),(2,1,2)]),(0,[(0,2,3),(1,1,3)]),(2,[(0,3,4)]),(6,[(1,0,4),(2,5,1)]),(6,[(2,0,3),(1,0,3)]),(7,[(1,1,3)]),(2,[(3,3,4)]),(0,[(3,2,3),(3,5,4)]),(0,[(3,2,3),(3,5,0)]),(6,[(3,1,4),(1,5,0)]),(6,[(3,1,4),(3,5,0)]),(1,[(2,2,4),(1,5,1)]),(7,[(1,1,4),(3,1,3)]),(7,[(1,1,3),(3,1,3)]),(7,[(0,1,3)]),(7,[(3,1,3),(2,0,1)]),(0,[(2,2,4),(3,5,0)]),(6,[(2,1,3)]),(6,[(2,1,3),(1,5,2)]),(7,[(1,1,4),(1,5,2)]),(7,[(1,1,4),(3,5,2)]),(0,[(3,2,3),(2,2,4)]),(0,[(2,2,4)]),(7,[(1,1,4)]),(6,[(3,0,4),(1,5,3)]),(6,[(2,0,4),(1,5,1)]),(6,[(2,0,4),(1,5,3)]),(7,[(1,0,1)]),(9,[(0,1,3)]),(7,[(0,0,1)]),(7,[(0,0,1),(3,5,3)]),(7,[(3,0,1),(3,5,3)]),(7,[(2,0,1)]),(7,[(0,0,3)]),(7,[(3,0,3)]),(7,[(1,0,3)]),(2,[(2,1,4)]),(7,[(1,0,3),(2,5,1)]),(1,[(1,1,2),(1,5,4)]),(6,[(1,1,4)]),(0,[(0,0,2),(1,5,3)]),(6,[(1,1,3)]),(0,[(0,0,2),(1,5,4)]),(7,[(2,1,2)]),(6,[(2,0,1)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(2,1,3)]),(6,[(1,0,3)]),(0,[(0,0,3),(2,5,2)]),(6,[(2,1,4)]),(0,[(2,0,2),(1,5,3)]),(0,[(2,0,2)]),(0,[(2,0,2),(3,5,3)]),(0,[(2,0,2),(1,5,4)]),(0,[(1,2,4),(3,5,0)]),(0,[(1,2,4),(2,0,2)]),(6,[(0,1,3)]),(0,[(2,2,4),(2,0,2)]),(6,[(3,0,1)]),(0,[(0,1,2),(2,0,2)]),(6,[(0,0,1)]),(7,[(3,1,2),(0,0,1)]),(0,[(2,1,2),(2,0,2)]),(0,[(1,1,4),(2,0,2)]),(0,[(2,1,4),(2,0,2)]),(0,[(0,0,3),(1,5,2)]),(6,[(1,3,4)]),(0,[(0,0,3),(1,5,4)]),(7,[(0,2,3)]),(0,[(0,0,3),(2,5,4)]),(6,[(3,3,4)]),(0,[(0,0,3)]),(6,[(2,3,4)]),(6,[(2,0,4)]),(6,[(1,0,4)]),(7,[(2,2,3)]),(0,[(1,1,4),(0,0,3)]),(0,[(2,1,4),(0,0,3)]),(0,[(2,0,3),(1,5,4)]),(0,[(2,0,3),(1,5,1)]),(0,[(2,0,3),(3,5,1)]),(0,[(3,2,3)]),(0,[(1,2,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(6,[(0,3,4)]),(6,[(3,0,4)]),(6,[(0,0,4)]),(7,[(1,1,2)]),(6,[(3,1,3)]),(0,[(2,0,4),(1,5,2)]),(0,[(2,0,4),(1,5,3)]),(7,[(1,2,3)]),(0,[(2,0,4),(3,5,3)]),(0,[(2,0,4)]),(6,[(1,0,1)]),(0,[(0,0,1),(1,5,2)]),(0,[(0,0,1),(1,5,3)]),(0,[(0,0,1),(3,5,3)]),(0,[(0,0,1),(1,5,4)]),(7,[(0,0,2)]),(0,[(0,0,1)]),(0,[(1,1,4),(0,0,1)]),(0,[(2,0,1),(1,5,2)]),(0,[(2,0,1),(1,5,3)]),(0,[(2,0,1),(3,5,3)]),(0,[(2,0,1),(1,5,4)]),(7,[(3,0,2)]),(0,[(2,0,1)]),(0,[(2,1,4),(2,0,1)]),(0,[(0,2,3),(1,5,4)]),(0,[(0,2,3),(1,2,3)]),(0,[(0,2,3),(1,2,4)]),(7,[(2,1,3)]),(0,[(0,2,3),(1,1,4)]),(0,[(2,1,4),(0,2,3)]),(0,[(1,2,3),(0,5,0)]),(0,[(3,2,3),(1,2,3)]),(0,[(1,2,4),(1,5,3)]),(0,[(1,2,3),(2,5,4)]),(0,[(1,2,3),(1,1,4)]),(0,[(2,1,4),(1,2,3)]),(0,[(2,2,3),(3,5,0)]),(0,[(2,2,3),(1,5,4)]),(0,[(3,2,3),(2,2,3)]),(0,[(1,1,4),(2,2,3)]),(0,[(2,1,4),(2,2,3)]),(0,[(1,2,4),(3,5,3)]),(6,[(3,1,4),(3,5,3)]),(0,[(1,2,4),(3,2,3)]),(0,[(0,1,2),(3,2,3)]),(7,[(3,1,3),(0,0,1)]),(0,[(2,1,2),(3,2,3)]),(7,[(2,0,3)]),(0,[(1,1,4),(3,2,3)]),(0,[(2,1,4),(3,2,3)]),(0,[(1,2,4),(0,5,0)]),(0,[(1,2,4),(0,5,3)]),(1,[(2,1,4)]),(0,[(1,2,4),(2,5,3)]),(0,[(2,2,4),(1,5,3)]),(6,[(2,1,3),(1,5,4)]),(6,[(2,1,3),(3,5,4)]),(0,[(2,2,4),(1,3,4)]),(0,[(0,1,2),(3,5,0)]),(0,[(0,1,2),(1,5,3)]),(7,[(0,0,1),(1,5,3)]),(0,[(0,1,2),(3,5,3)]),(0,[(0,1,2),(1,5,4)]),(0,[(0,1,2),(1,1,3)]),(0,[(0,1,2),(1,1,4)]),(0,[(1,1,2),(0,5,0)]),(0,[(1,1,2),(0,5,3)]),(0,[(1,1,2),(2,5,3)]),(0,[(2,1,4),(1,1,2)]),(0,[(1,1,2),(2,5,4)]),(0,[(3,1,2),(3,5,0)]),(0,[(3,1,2),(1,5,3)]),(7,[(3,0,1),(1,5,3)]),(0,[(3,1,2),(3,5,3)]),(0,[(3,1,2),(1,5,4)]),(7,[(3,0,1)]),(0,[(3,1,2),(2,1,3)]),(0,[(2,1,4),(3,1,2)]),(0,[(2,1,2),(3,5,0)]),(0,[(2,1,2),(1,5,3)]),(0,[(2,1,2),(3,5,3)]),(0,[(1,1,4),(2,1,2)]),(0,[(1,3,4),(0,5,0)]),(0,[(1,3,4),(2,5,2)]),(0,[(2,3,4),(1,3,4)]),(0,[(2,3,4),(3,5,0)]),(0,[(2,3,4),(1,5,2)]),(0,[(0,1,3),(3,5,0)]),(0,[(0,1,3),(1,5,2)]),(0,[(0,1,3),(1,5,4)]),(0,[(0,1,3),(1,1,3)]),(0,[(0,1,3),(1,1,4)]),(0,[(1,1,3),(0,5,0)]),(0,[(1,1,3),(0,5,2)]),(6,[(1,0,4),(0,5,1)]),(7,[(1,0,3),(0,5,1)]),(0,[(2,1,4),(1,1,3)]),(0,[(1,1,3),(2,5,4)]),(0,[(3,1,3),(3,5,0)]),(0,[(3,1,3),(1,5,2)]),(0,[(3,1,3),(2,1,3)]),(0,[(2,1,4),(3,1,3)]),(0,[(2,1,3),(3,5,0)]),(0,[(2,1,3),(1,5,2)]),(0,[(2,1,3),(1,5,4)]),(0,[(1,1,4),(2,1,3)]),(0,[(1,1,4),(0,5,0)]),(0,[(1,1,4),(2,5,2)]),(0,[(1,1,4),(0,5,3)]),(0,[(1,1,4),(2,5,3)]),(0,[(1,1,4),(0,5,2)]),(0,[(2,1,4),(3,5,0)]),(0,[(2,1,4),(1,5,2)]),(0,[(2,1,4),(1,5,3)]),(0,[(2,1,4),(3,5,3)]),(0,[(2,1,4),(3,5,2)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[9,17,19,20,21,22,23,25,33,34,35,36,37,41,42,43,46,47,49,51,52,53,54,57],[1,2,3,4,5,6,7,8,10,11,12,13,14,16,18,24,26,27,28,30,31,32,40,44,45,48,50,56,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [512,131072,524288,1048576,2097152,4194304,8388608,33554432,8589934592,17179869184,34359738368,68719476736,137438953472,2199023255552,4398046511104,8796093022208,70368744177664,140737488355328,562949953421312,2251799813685248,4503599627370496,9007199254740992,18014398509481984,144115188075855872]
def s27_QM : List Nat := [2,4,8,16,32,64,128,256,1024,2048,4096,8192,16384,65536,262144,16777216,67108864,134217728,268435456,1073741824,2147483648,4294967296,1099511627776,17592186044416,35184372088832,281474976710656,1125899906842624,72057594037927936,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 316 316 17179869183 24 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,68719476735]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[22,45,39,33,18,36,43,54,2,64,70,98,30,6,55,111],[51,157,50,44,52,13,47,63,26,91,97,14,120,140,99,185],[27,69,112,178,138,60,41,96,191,20,225,40,124,38,78,128],[181,314,15,49,90,93,94,192,245,0,57,139,151,152,155,156],[95,141,35,74,153,154,161,196,206,212,23,53,92,108,129,193],[219,252,315,122,133,194,195,213,220,42,143,4,341,123,135,176],[46,530,184,273,330,371,61,533,145,180,199,291,322,329,28,105],[147,3,10,332,12,351,358,362,364,37,369,405,100,150,170,183],[198,305,306,307,311,312,316,320,325,331,335,338,340,349,56,370],[397,431,85,86,456,496,557,116,617,159,317,318,321,323,324,327],[328,333,337,344,345,347,348,352,354,355,365,374,66,398,410,429],[430,440,472,101,503,109,537,115,620,130,168,319,5,326,334,336],[343,346,350,357,363,366,19,372,378,379,381,65,383,384,388,396],[400,402,404,408,75,416,418,419,426,428,455,457,465,468,469,474],[478,489,493,110,511,516,528,531,540,547,558,573,584,592,636,703],[310,339,342,353,356,359,360,361,58,367,375,377,387,390,391,392],[393,395,399,401,403,407,421,422,427,438,445]]
def s27_d_2 : List (List Nat) := [[w308,w78,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 1 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w8,w309,w78,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 1) (nx := s27_x_2) (decHints s27_P 1 [2895]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w26,w19,w0,w17,w5],[w1,w26,w0,w31,w5],[w16,w26,w0,w17,w5],[w8,w1,w179,w2,w0],[w8,w1,w73,w0,w6],[w1,w73,w0,w17,w5],[w8,w18,w13,w0,w6],[w18,w13,w0,w17,w5],[w120,w18,w2,w0,w6],[w8,w16,w121,w0,w6],[w8,w78,w19,w0,w6],[w16,w121,w0,w17,w5],[w2,w98,w0,w17,w5],[w61,w2,w0,w17,w5],[w36,w2,w0,w31,w5],[w20,w99,w0,w17,w5],[w61,w20,w0,w17,w5],[w1,w20,w0,w31,w5],[w7,w19,w38,w0,w89],[w19,w20,w0,w17,w5],[w310,w2,w0,w17,w5],[w16,w20,w0,w17,w5],[w8,w1,w59,w0,w6],[w1,w59,w0,w17,w5],[w19,w38,w0,w9,w6],[w34,w1,w79,w2,w9],[w7,w19,w38,w0,w9],[w19,w38,w24,w9,w5],[w19,w38,w0,w9,w44],[w54,w19,w38,w0,w9],[w1,w53,w42,w25,w0],[w19,w38,w0,w4,w80],[w8,w16,w122,w0,w6],[w8,w1,w2,w311,w0],[w8,w180,w19,w0,w6],[w8,w50,w2,w19,w0],[w8,w16,w50,w2,w0],[w16,w122,w0,w17,w5],[w34,w64,w1,w3,w2],[w50,w19,w38,w0,w4],[w176,w1,w50,w2,w0],[w64,w1,w2,w0,w31],[w312,w3,w0,w4,w5],[w19,w38,w24,w4,w85],[w90,w19,w38,w24,w4],[w19,w38,w0,w17,w6],[w8,w1,w2,w313,w6],[w19,w38,w0,w86,w5],[w1,w181,w0,w31,w5],[w182,w1,w2,w0,w31],[w7,w34,w72,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 1) (nx := s27_x_3) (decHints s27_P 1 [2895]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 51 = s27_d_4.length := by decide +kernel
def s27_d_5_0 : List (List Nat) := [[w78,w3,w0,w183,w4,w5],[w184,w78,w3,w0,w4,w5],[w78,w3,w26,w0,w4,w6],[w7,w78,w3,w26,w0,w4],[w1,w26,w0,w4,w17,w5],[w1,w26,w0,w17,w5],[w33,w1,w26,w0,w4,w6],[w1,w3,w26,w314,w4,w5],[w1,w3,w315,w26,w4,w5],[w7,w1,w3,w26,w0,w12],[w23,w1,w26,w0,w4,w5],[w1,w123,w26,w0,w4,w5],[w1,w3,w26,w0,w28,w5],[w48,w1,w26,w0,w4,w5],[w7,w1,w3,w26,w0,w6],[w48,w1,w26,w0,w4,w6],[w7,w1,w3,w2,w0,w185],[w100,w1,w2,w0,w17,w5],[w1,w2,w26,w0,w17,w5],[w16,w37,w2,w0,w17,w5],[w37,w1,w2,w0,w31,w5],[w1,w3,w2,w0,w101,w6],[w7,w1,w3,w2,w0,w101],[w1,w3,w2,w0,w101,w316],[w317,w1,w3,w2,w0,w101],[w8,w102,w1,w2,w0,w6],[w1,w3,w179,w2,w0,w4],[w318,w1,w3,w2,w0,w4],[w1,w3,w144,w0,w4,w6],[w7,w1,w3,w144,w0,w4],[w1,w3,w2,w0,w186,w6],[w1,w73,w0,w4,w11,w5],[w8,w1,w73,w0,w4,w5],[w8,w1,w75,w2,w0,w6],[w1,w32,w73,w0,w4,w5],[w1,w75,w2,w0,w17,w5],[w33,w1,w73,w0,w4,w5],[w61,w3,w73,w0,w4,w5],[w1,w3,w73,w0,w4,w6],[w7,w1,w3,w73,w0,w4],[w7,w1,w3,w2,w0,w187],[w16,w3,w2,w0,w76,w6],[w91,w3,w2,w0,w76,w6],[w1,w79,w2,w0,w76,w6],[w48,w1,w2,w0,w76,w6],[w3,w13,w98,w0,w4,w5],[w18,w13,w0,w4,w11,w5],[w8,w18,w13,w0,w4,w5],[w18,w32,w13,w0,w4,w5],[w18,w33,w13,w0,w4,w5],[w18,w3,w13,w0,w4,w6],[w7,w18,w3,w13,w0,w4],[w120,w18,w2,w0,w4,w5],[w8,w14,w18,w2,w0,w6],[w14,w18,w2,w0,w17,w5],[w18,w1,w2,w0,w17,w6],[w8,w1,w2,w121,w0,w6],[w8,w78,w1,w2,w0,w6],[w8,w188,w1,w2,w0,w6],[w8,w1,w145,w2,w0,w6],[w8,w16,w18,w2,w0,w6],[w8,w18,w91,w2,w0,w6],[w1,w2,w121,w0,w17,w5],[w16,w18,w2,w0,w17,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 51) (nx := s27_x_4) (decHints s27_P 41 [3437643168198221805,503083231321491584,10110309517770485871,1800400910999850063,9470848951157977407,15344485025167933759,4650095]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w18,w189,w2,w0,w17,w5],[w146,w1,w3,w2,w0,w6],[w3,w88,w13,w0,w4,w5],[w15,w3,w13,w0,w4,w6],[w7,w15,w3,w13,w0,w4],[w190,w1,w3,w2,w0,w6],[w7,w16,w3,w2,w0,w71],[w7,w147,w1,w3,w2,w0],[w7,w34,w15,w1,w3,w2],[w7,w319,w1,w2,w0,w4],[w1,w22,w13,w0,w4,w6],[w7,w1,w22,w13,w0,w4],[w1,w22,w2,w0,w60,w6],[w1,w22,w68,w0,w4,w6],[w7,w1,w22,w68,w0,w4],[w1,w22,w20,w0,w4,w5],[w1,w22,w25,w0,w4,w5],[w1,w22,w2,w24,w4,w5],[w8,w1,w22,w2,w0,w6],[w1,w3,w191,w0,w4,w5],[w124,w1,w3,w2,w0,w6],[w1,w22,w191,w0,w4,w5],[w124,w1,w22,w2,w0,w6],[w1,w22,w2,w0,w28,w5],[w1,w22,w2,w51,w4,w5],[w7,w1,w22,w2,w0,w6],[w16,w22,w2,w0,w4,w6],[w1,w22,w2,w51,w4,w6],[w34,w1,w22,w2,w4,w6],[w7,w16,w22,w2,w0,w4],[w1,w39,w13,w0,w4,w6],[w7,w1,w39,w13,w0,w4],[w1,w39,w2,w0,w60,w6],[w1,w39,w68,w0,w4,w6],[w7,w1,w39,w68,w0,w4],[w1,w39,w2,w0,w28,w5],[w7,w1,w39,w2,w0,w6],[w16,w39,w2,w0,w4,w6],[w7,w16,w39,w2,w0,w4],[w1,w3,w13,w0,w60,w6],[w3,w320,w13,w0,w4,w5],[w148,w3,w13,w0,w4,w6],[w7,w148,w3,w13,w0,w4],[w321,w1,w3,w13,w0,w5],[w1,w3,w13,w322,w0,w4],[w323,w1,w3,w13,w0,w4],[w1,w3,w13,w0,w9,w5],[w1,w3,w13,w0,w4,w40],[w1,w3,w42,w13,w0,w4],[w1,w3,w324,w0,w4,w5],[w1,w3,w325,w0,w4,w5],[w1,w3,w13,w24,w4,w5],[w8,w1,w3,w13,w0,w6],[w1,w3,w13,w0,w17,w5],[w192,w7,w1,w3,w13,w0],[w326,w1,w3,w13,w0,w5],[w1,w327,w13,w0,w4,w5],[w1,w328,w13,w0,w4,w5],[w1,w3,w13,w0,w28,w5],[w1,w3,w13,w51,w4,w5],[w7,w1,w3,w13,w0,w6],[w1,w3,w13,w51,w4,w6],[w34,w1,w3,w13,w4,w6],[w1,w3,w68,w0,w60,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 51) (nx := s27_x_4) (decHints s27_P 9 [16104887621999602475,759429390924032]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w16,w3,w2,w0,w60,w6],[w1,w3,w2,w51,w60,w6],[w34,w1,w3,w2,w60,w6],[w120,w1,w3,w2,w0,w6],[w1,w3,w329,w0,w4,w5],[w149,w1,w3,w2,w0,w6],[w1,w330,w2,w0,w4,w6],[w1,w3,w331,w0,w4,w6],[w7,w1,w332,w2,w0,w4],[w7,w1,w3,w333,w0,w4],[w1,w3,w2,w125,w9,w5],[w193,w1,w3,w2,w0,w6],[w1,w3,w2,w24,w126,w5],[w1,w127,w20,w0,w4,w5],[w7,w1,w3,w2,w0,w194],[w1,w3,w2,w0,w128,w6],[w36,w1,w2,w0,w17,w5],[w36,w3,w2,w0,w128,w6],[w2,w98,w0,w4,w11,w5],[w61,w2,w0,w4,w11,w5],[w33,w2,w98,w0,w4,w5],[w61,w33,w2,w0,w4,w5],[w36,w2,w0,w4,w17,w5],[w36,w2,w0,w17,w5],[w36,w33,w2,w0,w4,w6],[w7,w36,w3,w2,w0,w12],[w36,w23,w2,w0,w4,w5],[w36,w48,w2,w0,w4,w5],[w7,w36,w3,w2,w0,w6],[w3,w2,w98,w0,w4,w6],[w61,w3,w2,w0,w4,w6],[w36,w48,w2,w0,w4,w6],[w7,w3,w2,w98,w0,w4],[w7,w61,w3,w2,w0,w4],[w20,w99,w0,w4,w11,w5],[w33,w20,w99,w0,w4,w5],[w3,w20,w99,w0,w4,w6],[w7,w3,w20,w99,w0,w4],[w61,w334,w20,w0,w4,w5],[w61,w20,w0,w4,w11,w5],[w61,w33,w20,w0,w4,w5],[w61,w3,w20,w0,w4,w6],[w7,w61,w3,w20,w0,w4],[w1,w20,w0,w4,w17,w5],[w1,w20,w0,w17,w5],[w33,w1,w20,w0,w4,w6],[w335,w3,w20,w0,w4,w5],[w336,w3,w20,w0,w4,w5],[w337,w3,w20,w0,w4,w5],[w7,w1,w3,w20,w0,w12],[w23,w1,w20,w0,w4,w5],[w48,w1,w20,w0,w4,w5],[w7,w1,w3,w20,w0,w6],[w48,w1,w20,w0,w4,w6],[w7,w3,w2,w19,w0,w89],[w7,w16,w3,w2,w0,w89],[w7,w1,w2,w38,w0,w89],[w109,w2,w19,w0,w4,w5],[w16,w109,w2,w0,w4,w5],[w109,w1,w2,w0,w4,w6],[w7,w109,w1,w2,w0,w4],[w65,w1,w29,w2,w0,w6],[w29,w2,w19,w0,w17,w5],[w16,w29,w2,w0,w17,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 51) (nx := s27_x_4) (decHints s27_P 38 [8031035393856996207,62919084622750709,18086702278027251195,4604078770222063491,4103781501998434440,130782815911759]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w1,w2,w20,w0,w17,w5],[w1,w29,w2,w0,w31,w5],[w7,w150,w1,w3,w2,w0],[w65,w10,w1,w2,w0,w6],[w65,w3,w2,w19,w0,w6],[w65,w16,w3,w2,w0,w6],[w65,w1,w3,w2,w51,w6],[w65,w34,w1,w3,w2,w6],[w1,w3,w2,w0,w151,w6],[w1,w3,w59,w0,w9,w5],[w1,w3,w53,w59,w0,w5],[w1,w3,w59,w0,w4,w40],[w1,w3,w42,w59,w0,w4],[w1,w59,w0,w4,w11,w5],[w8,w1,w59,w0,w4,w5],[w1,w32,w59,w0,w4,w5],[w33,w1,w59,w0,w4,w5],[w1,w3,w195,w59,w4,w5],[w1,w3,w59,w0,w4,w6],[w7,w1,w3,w59,w0,w4],[w8,w58,w1,w2,w0,w6],[w58,w1,w2,w0,w17,w5],[w1,w3,w2,w0,w9,w44],[w103,w1,w3,w2,w0,w9],[w1,w3,w2,w0,w9,w80],[w54,w1,w3,w2,w0,w9],[w152,w1,w2,w0,w9,w5],[w10,w1,w25,w0,w9,w5],[w10,w1,w2,w45,w9,w5],[w8,w10,w1,w2,w0,w44],[w1,w3,w50,w2,w0,w9],[w64,w1,w3,w2,w0,w9],[w1,w32,w2,w0,w9,w40],[w3,w2,w19,w0,w9,w40],[w16,w3,w2,w0,w9,w40],[w69,w1,w2,w0,w9,w40],[w3,w42,w2,w19,w0,w9],[w16,w3,w42,w2,w0,w9],[w69,w1,w42,w2,w0,w9],[w34,w1,w3,w2,w9,w5],[w3,w2,w19,w0,w9,w6],[w16,w3,w2,w0,w9,w6],[w1,w2,w38,w0,w9,w6],[w69,w1,w2,w0,w9,w6],[w1,w79,w2,w0,w9,w6],[w48,w1,w2,w0,w9,w6],[w1,w3,w2,w51,w9,w6],[w34,w1,w3,w2,w9,w6],[w1,w3,w2,w52,w9,w5],[w7,w1,w3,w2,w52,w9],[w7,w1,w3,w2,w70,w9],[w7,w3,w2,w19,w0,w9],[w7,w16,w3,w2,w0,w9],[w7,w1,w2,w38,w0,w9],[w7,w69,w1,w2,w0,w9],[w1,w3,w2,w0,w9,w338],[w339,w1,w3,w2,w0,w9],[w1,w3,w340,w0,w9,w5],[w3,w2,w19,w24,w9,w5],[w16,w3,w2,w24,w9,w5],[w1,w2,w38,w24,w9,w5],[w1,w3,w2,w24,w9,w44],[w54,w1,w3,w2,w24,w9],[w196,w3,w2,w0,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 51) (nx := s27_x_4) (decHints s27_P 24 [17757573424889659215,12352230693906333445,3392883284667019179,6410187407232013041,3243]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w197,w1,w3,w0,w9,w5],[w54,w1,w3,w2,w0,w44],[w3,w2,w19,w0,w9,w44],[w16,w3,w2,w0,w9,w44],[w196,w3,w2,w0,w9,w44],[w341,w3,w2,w0,w9,w44],[w1,w2,w38,w0,w9,w44],[w69,w1,w2,w0,w9,w44],[w1,w79,w2,w0,w9,w44],[w342,w1,w2,w0,w9,w44],[w1,w3,w343,w0,w9,w44],[w197,w1,w3,w0,w9,w44],[w1,w3,w2,w344,w9,w44],[w34,w1,w3,w2,w9,w44],[w54,w1,w3,w2,w52,w9],[w54,w1,w3,w2,w345,w9],[w54,w3,w2,w19,w0,w9],[w54,w16,w3,w2,w0,w9],[w54,w1,w2,w38,w0,w9],[w54,w69,w1,w2,w0,w9],[w1,w32,w53,w2,w0,w40],[w3,w53,w2,w19,w0,w40],[w16,w3,w53,w2,w0,w40],[w3,w53,w42,w2,w19,w0],[w16,w3,w53,w42,w2,w0],[w69,w1,w53,w42,w2,w0],[w10,w1,w25,w0,w4,w40],[w10,w1,w2,w45,w4,w40],[w103,w1,w3,w2,w0,w12],[w103,w3,w2,w19,w0,w4],[w103,w16,w3,w2,w0,w4],[w10,w1,w42,w25,w0,w4],[w10,w1,w42,w2,w45,w4],[w8,w10,w1,w2,w0,w80],[w3,w2,w19,w0,w4,w80],[w16,w3,w2,w0,w4,w80],[w1,w2,w38,w0,w4,w80],[w69,w1,w2,w0,w4,w80],[w10,w152,w1,w2,w0,w6],[w10,w25,w129,w0,w4,w5],[w110,w10,w25,w0,w4,w5],[w10,w2,w19,w45,w4,w5],[w16,w10,w2,w45,w4,w5],[w8,w1,w50,w2,w0,w5],[w8,w34,w10,w1,w2,w5],[w10,w1,w2,w0,w17,w6],[w8,w1,w2,w122,w0,w6],[w8,w180,w1,w2,w0,w6],[w8,w198,w1,w2,w0,w6],[w8,w10,w1,w50,w2,w0],[w8,w1,w50,w2,w0,w6],[w8,w1,w50,w2,w0],[w8,w10,w2,w19,w0,w6],[w8,w16,w10,w2,w0,w6],[w8,w10,w1,w2,w51,w6],[w8,w34,w10,w1,w2,w6],[w34,w10,w1,w32,w2,w4],[w1,w2,w122,w0,w17,w5],[w10,w2,w19,w0,w17,w5],[w16,w10,w2,w0,w17,w5],[w10,w1,w2,w199,w17,w5],[w130,w10,w1,w2,w17,w5],[w64,w1,w3,w2,w0,w12],[w7,w1,w3,w50,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 51) (nx := s27_x_4) (decHints s27_P 31 [17973605464952731759,12032052136464363414,16706867593129717629,18032264458614864562,17307205789602836406,32139]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_5 : List (List Nat) := [[w7,w34,w10,w1,w3,w2],[w64,w1,w3,w2,w0,w6],[w3,w50,w2,w19,w0,w4],[w16,w3,w50,w2,w0,w4],[w1,w50,w2,w38,w0,w4],[w69,w1,w50,w2,w0,w4],[w54,w1,w3,w50,w2,w0],[w34,w10,w1,w79,w2,w4],[w77,w64,w1,w2,w0,w4],[w64,w1,w3,w2,w0,w44],[w64,w3,w2,w19,w0,w4],[w16,w64,w3,w2,w0,w4],[w66,w3,w346,w0,w4,w5],[w23,w66,w2,w0,w4,w5],[w66,w3,w2,w0,w28,w5],[w3,w200,w129,w0,w4,w5],[w201,w3,w129,w0,w4,w5],[w110,w3,w0,w202,w4,w5],[w203,w110,w3,w0,w4,w5],[w347,w3,w25,w0,w4,w5],[w348,w3,w25,w0,w4,w5],[w1,w3,w25,w0,w349,w5],[w1,w3,w25,w0,w4,w350],[w1,w3,w25,w351,w0,w4],[w352,w3,w25,w0,w4,w5],[w353,w3,w25,w0,w4,w5],[w1,w3,w25,w0,w354,w5],[w23,w1,w25,w0,w4,w5],[w1,w3,w25,w0,w28,w5],[w1,w111,w25,w0,w4,w5],[w1,w3,w25,w0,w92,w5],[w1,w3,w2,w45,w28,w5],[w1,w3,w2,w45,w355,w5],[w23,w1,w2,w24,w4,w5],[w1,w3,w356,w24,w4,w5],[w90,w1,w3,w2,w4,w85],[w3,w2,w19,w24,w4,w85],[w16,w3,w2,w24,w4,w85],[w1,w2,w38,w24,w4,w85],[w23,w1,w2,w24,w4,w85],[w90,w3,w2,w19,w24,w4],[w90,w16,w3,w2,w24,w4],[w90,w1,w2,w38,w24,w4],[w8,w1,w111,w2,w0,w6],[w3,w2,w19,w0,w17,w6],[w16,w3,w2,w0,w17,w6],[w1,w2,w38,w0,w17,w6],[w8,w204,w1,w2,w0,w6],[w8,w1,w2,w357,w0,w6],[w8,w358,w1,w2,w0,w6],[w8,w1,w205,w2,w0,w6],[w8,w48,w2,w19,w0,w6],[w8,w16,w48,w2,w0,w6],[w8,w1,w206,w2,w0,w6],[w1,w3,w2,w0,w207,w6],[w208,w1,w3,w2,w0,w6],[w1,w3,w2,w0,w86,w6],[w3,w2,w19,w0,w86,w5],[w16,w3,w2,w0,w86,w5],[w1,w2,w38,w0,w86,w5],[w1,w3,w2,w0,w86,w359],[w23,w1,w2,w0,w4,w104],[w112,w1,w3,w2,w0,w104],[w23,w32,w2,w19,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_5 : LevelN true s27_T 5 s27_d_5_5 := levelStep_fast (nl := 51) (nx := s27_x_4) (decHints s27_P 24 [8044553115715231087,17910671763528738556,13811408383527043030,18067385950454922235,626584]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_6 : List (List Nat) := [[w16,w23,w32,w2,w0,w4],[w7,w1,w3,w2,w0,w209],[w7,w1,w3,w2,w0,w210],[w1,w3,w2,w0,w131,w92],[w360,w3,w2,w0,w17,w5],[w361,w1,w3,w0,w17,w5],[w362,w1,w3,w2,w0,w12],[w1,w132,w3,w2,w52,w12],[w7,w3,w2,w19,w52,w12],[w7,w16,w3,w2,w52,w12],[w7,w3,w2,w19,w70,w12],[w7,w16,w3,w2,w70,w12],[w7,w3,w2,w19,w0,w28],[w7,w16,w3,w2,w0,w28],[w1,w3,w2,w0,w211,w6],[w212,w1,w3,w2,w0,w6],[w112,w1,w3,w2,w0,w133],[w363,w1,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w213],[w153,w3,w2,w19,w0,w4],[w153,w16,w3,w2,w0,w4],[w7,w1,w3,w2,w0,w214],[w7,w93,w2,w19,w0,w4],[w7,w16,w93,w2,w0,w4],[w134,w1,w3,w0,w4,w5],[w7,w1,w3,w2,w0,w31],[w3,w2,w19,w0,w31,w5],[w16,w3,w2,w0,w31,w5],[w154,w3,w2,w0,w31,w5],[w215,w3,w2,w0,w31,w5],[w69,w1,w2,w0,w31,w5],[w1,w3,w216,w0,w31,w5],[w134,w1,w3,w0,w31,w5],[w1,w3,w2,w24,w31,w5],[w130,w1,w3,w2,w31,w5],[w217,w1,w2,w0,w31,w5],[w23,w1,w181,w0,w4,w5],[w23,w154,w2,w0,w4,w5],[w134,w23,w1,w0,w4,w5],[w7,w23,w1,w2,w0,w31],[w1,w2,w364,w0,w31,w5],[w23,w2,w19,w0,w31,w5],[w16,w23,w2,w0,w31,w5],[w23,w154,w2,w0,w31,w5],[w23,w215,w2,w0,w31,w5],[w23,w1,w216,w0,w31,w5],[w134,w23,w1,w0,w31,w5],[w23,w1,w2,w24,w31,w5],[w130,w23,w1,w2,w31,w5],[w365,w23,w1,w2,w0,w31],[w23,w155,w2,w19,w0,w5],[w16,w23,w155,w2,w0,w5],[w23,w182,w1,w2,w0,w4],[w7,w23,w2,w19,w0,w4],[w7,w16,w23,w2,w0,w4],[w1,w3,w2,w0,w28,w92],[w366,w3,w2,w0,w28,w5],[w1,w3,w367,w0,w28,w5],[w1,w3,w2,w0,w28,w213],[w41,w3,w2,w19,w0,w28],[w41,w16,w3,w2,w0,w28],[w218,w1,w3,w2,w0,w6],[w7,w34,w3,w2,w19,w0],[w7,w34,w16,w3,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_6 : LevelN true s27_T 5 s27_d_5_6 := levelStep_fast (nl := 51) (nx := s27_x_4) (decHints s27_P 12 [3399081911339184175,7998689803916873200,4578060543]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_7 : List (List Nat) := [[w7,w34,w72,w1,w3,w2],[w77,w2,w19,w0,w4,w5],[w16,w77,w2,w0,w4,w5],[w7,w135,w2,w19,w0,w4],[w7,w16,w135,w2,w0,w4],[w7,w77,w1,w2,w0,w31],[w7,w77,w2,w19,w0,w4],[w7,w16,w77,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_7 : LevelN true s27_T 5 s27_d_5_7 := levelStep_fast (nl := 51) (nx := s27_x_4) (decHints s27_P 3 [730397327]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := (((s27_d_5_0 ++ s27_d_5_1) ++ (s27_d_5_2 ++ s27_d_5_3)) ++ ((s27_d_5_4 ++ s27_d_5_5) ++ (s27_d_5_6 ++ s27_d_5_7)))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append (LevelN_append s27_l_5_0 s27_l_5_1) (LevelN_append s27_l_5_2 s27_l_5_3)) (LevelN_append (LevelN_append s27_l_5_4 s27_l_5_5) (LevelN_append s27_l_5_6 s27_l_5_7)))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 456 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w78,w3,w26,w0,w4,w5],[w1,w26,w0,w4,w11,w5],[w33,w1,w26,w0,w4,w5],[w1,w3,w195,w26,w0,w4,w5],[w1,w3,w26,w0,w183,w4,w5],[w184,w1,w3,w26,w0,w4,w5],[w368,w1,w3,w26,w0,w4,w5],[w1,w3,w26,w0,w4,w369,w5],[w370,w1,w3,w26,w0,w4,w5],[w1,w3,w371,w26,w0,w4,w5],[w1,w3,w26,w0,w4,w5,w372],[w373,w1,w3,w26,w0,w4,w5],[w374,w1,w3,w26,w0,w4,w5],[w1,w3,w26,w0,w4,w12,w5],[w35,w1,w3,w26,w0,w4,w5],[w1,w3,w26,w46,w0,w4,w5],[w1,w3,w26,w0,w4,w5,w43],[w47,w1,w3,w26,w0,w4,w5],[w41,w1,w3,w26,w0,w4,w5],[w1,w3,w26,w0,w4,w5,w6],[w1,w3,w26,w0,w4,w6],[w7,w1,w3,w26,w0,w4,w5],[w7,w1,w3,w26,w0,w4],[w375,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w156,w4,w6],[w7,w1,w3,w2,w0,w156,w4],[w1,w3,w2,w0,w4,w185,w5],[w100,w1,w2,w0,w4,w11,w5],[w33,w100,w1,w2,w0,w4,w5],[w100,w1,w3,w2,w0,w4,w6],[w7,w100,w1,w3,w2,w0,w4],[w37,w1,w2,w0,w4,w17,w5],[w37,w1,w2,w0,w17,w5],[w33,w37,w1,w2,w0,w4,w6],[w376,w1,w3,w2,w0,w4,w5],[w7,w37,w1,w3,w2,w0,w12],[w377,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w378,w4,w5],[w379,w1,w3,w2,w0,w4,w5],[w23,w37,w1,w2,w0,w4,w5],[w380,w1,w3,w2,w0,w4,w5],[w37,w1,w123,w2,w0,w4,w5],[w37,w1,w3,w2,w0,w28,w5],[w381,w1,w3,w2,w0,w4,w5],[w219,w1,w3,w2,w0,w4,w5],[w48,w37,w1,w2,w0,w4,w5],[w7,w37,w1,w3,w2,w0,w6],[w219,w1,w3,w2,w0,w4,w6],[w48,w37,w1,w2,w0,w4,w6],[w220,w1,w3,w2,w0,w4,w5],[w7,w220,w1,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w101,w5],[w1,w3,w2,w0,w101,w5],[w8,w102,w1,w2,w0,w4,w5],[w102,w1,w32,w2,w0,w4,w5],[w102,w1,w3,w2,w0,w4,w6],[w7,w102,w1,w3,w2,w0,w4],[w382,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w136,w4,w6],[w7,w1,w3,w2,w0,w136,w4],[w1,w3,w144,w0,w4,w5],[w1,w3,w2,w0,w4,w186,w5],[w157,w1,w3,w2,w0,w4,w6],[w7,w157,w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 181 [13329404765160126708,17334081184664449071,18379173517908201741,7203014021980556899,7201606561126473472,17360337298718782700,16070229193489702901,12929595871402575888,7999641059738834173,2589591743812858101,17361499507186501935,18379160360525467407,1986921136526717074,1004779626038490687,1140817049563467761,17899266718499397391,6273387077452034947,4568612135398248325,15946986763310396670,17613311137222188066,3418498471466089558,8572799177061884409,12781052964608483423,3421594661819592507,17582912707612465393,17850139776225210246,393374913384]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w18,w1,w3,w73,w0,w4,w5],[w1,w75,w2,w0,w4,w11,w5],[w8,w1,w75,w2,w0,w4,w5],[w1,w32,w75,w2,w0,w4,w5],[w33,w1,w75,w2,w0,w4,w5],[w1,w3,w73,w0,w4,w5],[w1,w3,w2,w0,w4,w187,w5],[w1,w3,w75,w2,w0,w4,w6],[w7,w1,w3,w75,w2,w0,w4],[w18,w1,w3,w2,w0,w76,w6],[w1,w3,w2,w0,w76,w12,w5],[w1,w3,w2,w0,w76,w5,w6],[w1,w3,w2,w0,w76,w6],[w18,w3,w13,w0,w4,w5],[w14,w18,w2,w0,w4,w11,w5],[w8,w14,w18,w2,w0,w4,w5],[w14,w18,w32,w2,w0,w4,w5],[w14,w18,w33,w2,w0,w4,w5],[w14,w18,w3,w2,w0,w4,w6],[w7,w14,w18,w3,w2,w0,w4],[w8,w18,w1,w2,w0,w12,w5],[w8,w18,w1,w2,w0,w5,w6],[w8,w18,w1,w2,w0,w6],[w18,w1,w2,w0,w4,w104,w5],[w18,w1,w32,w2,w0,w4,w43],[w18,w1,w32,w2,w0,w4,w6],[w18,w1,w2,w0,w4,w17,w5],[w18,w1,w2,w0,w17,w5],[w18,w33,w1,w2,w0,w4,w6],[w1,w3,w383,w2,w0,w4,w5],[w7,w18,w1,w3,w2,w0,w12],[w384,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w385,w4,w5],[w1,w3,w386,w2,w0,w4,w5],[w387,w1,w3,w2,w0,w4,w5],[w18,w1,w3,w2,w0,w28,w5],[w388,w1,w3,w2,w0,w4,w5],[w1,w3,w145,w2,w0,w4,w5],[w7,w18,w1,w3,w2,w0,w6],[w188,w1,w3,w2,w0,w4,w6],[w1,w3,w145,w2,w0,w4,w6],[w18,w91,w3,w2,w0,w4,w6],[w18,w1,w79,w2,w0,w4,w6],[w18,w48,w1,w2,w0,w4,w6],[w146,w1,w3,w2,w0,w4,w5],[w7,w146,w1,w3,w2,w0,w4],[w7,w389,w1,w3,w2,w0,w4],[w7,w18,w137,w3,w2,w0,w4],[w15,w3,w13,w0,w4,w5],[w14,w3,w88,w2,w0,w4,w5],[w14,w15,w3,w2,w0,w4,w6],[w7,w14,w15,w3,w2,w0,w4],[w190,w1,w3,w2,w0,w4,w5],[w1,w3,w88,w2,w0,w4,w6],[w7,w1,w3,w88,w2,w0,w4],[w7,w15,w1,w3,w2,w0,w71],[w8,w1,w3,w2,w0,w71,w5],[w7,w1,w3,w2,w0,w71,w5],[w7,w1,w3,w2,w0,w71],[w15,w1,w390,w2,w0,w4,w5],[w391,w15,w1,w2,w0,w4,w5],[w392,w1,w3,w2,w0,w4,w5],[w393,w1,w3,w2,w0,w4,w5],[w15,w1,w3,w25,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 183 [10304904136702535408,8614242731548517367,18262033780581005935,1980412797632757734,17371574755520790127,3701875277995478837,5530417323514506227,17797451228737640692,14119044293194415551,15271974589584929247,17578598896121149168,4290576806577094427,8205498025525834472,3891038643923391221,6849129780277178847,3432577321062150899,17679512925141143387,14347892680556449763,17938692938408328767,12966448249945665921,3936985822714917071,13035420569719865231,16080649612131537996,2157332657382309489,1725408910054912792,232787182047]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w15,w1,w3,w2,w45,w4,w5],[w8,w15,w1,w3,w2,w0,w6],[w1,w3,w394,w2,w0,w4,w5],[w395,w1,w3,w2,w0,w4,w5],[w396,w1,w3,w2,w0,w4,w5],[w1,w397,w3,w2,w0,w4,w5],[w15,w1,w3,w2,w0,w17,w5],[w7,w15,w1,w3,w2,w0,w12],[w15,w1,w93,w2,w0,w4,w5],[w23,w15,w1,w2,w0,w4,w5],[w147,w1,w3,w2,w0,w4,w5],[w34,w15,w1,w3,w2,w4,w5],[w7,w15,w1,w3,w2,w0,w6],[w398,w1,w3,w2,w0,w4,w6],[w147,w1,w3,w2,w0,w4,w6],[w15,w91,w3,w2,w0,w4,w6],[w15,w1,w3,w2,w51,w4,w6],[w34,w15,w1,w3,w2,w4,w6],[w221,w1,w3,w2,w0,w4,w5],[w7,w221,w1,w3,w2,w0,w4],[w7,w399,w1,w3,w2,w0,w4],[w1,w39,w22,w2,w0,w4,w5],[w1,w3,w22,w13,w0,w4,w5],[w1,w22,w13,w0,w4,w5],[w1,w22,w2,w0,w4,w60,w5],[w1,w22,w2,w0,w4,w5,w138],[w1,w22,w2,w0,w139,w4,w5],[w14,w1,w22,w2,w0,w4,w6],[w7,w14,w1,w22,w2,w0,w4],[w1,w29,w22,w2,w0,w4,w5],[w8,w1,w22,w2,w0,w4,w5],[w1,w32,w22,w2,w0,w4,w5],[w67,w1,w22,w2,w0,w4,w5],[w124,w1,w3,w2,w0,w4,w5],[w1,w3,w22,w2,w0,w4,w6],[w7,w1,w3,w22,w2,w0,w4],[w124,w1,w22,w2,w0,w4,w5],[w1,w400,w22,w2,w0,w4,w5],[w401,w1,w22,w2,w0,w4,w5],[w35,w1,w22,w2,w0,w4,w5],[w1,w22,w2,w46,w0,w4,w5],[w47,w1,w22,w2,w0,w4,w5],[w1,w22,w2,w0,w4,w5,w6],[w1,w22,w2,w0,w4,w6],[w7,w1,w22,w2,w0,w4,w5],[w7,w1,w22,w2,w0,w4],[w1,w39,w3,w13,w0,w4,w5],[w1,w39,w13,w0,w4,w5],[w1,w39,w2,w0,w4,w60,w5],[w1,w39,w2,w0,w4,w5,w138],[w1,w39,w2,w0,w139,w4,w5],[w14,w1,w39,w2,w0,w4,w6],[w7,w14,w1,w39,w2,w0,w4],[w35,w1,w39,w2,w0,w4,w5],[w1,w39,w2,w46,w0,w4,w5],[w47,w1,w39,w2,w0,w4,w5],[w1,w39,w2,w0,w4,w5,w6],[w1,w39,w2,w0,w4,w6],[w7,w1,w39,w2,w0,w4,w5],[w7,w1,w39,w2,w0,w4],[w1,w3,w13,w0,w4,w60,w5],[w1,w3,w13,w0,w4,w5,w138],[w1,w3,w13,w0,w139,w4,w5],[w14,w1,w3,w13,w0,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 147 [14930348517663707896,2458107361348434417,2532573160699921311,4674542711327289411,4391800833168403524,13318497996159026383,14325752204103728369,2879312637921807286,3638782441367785286,17681016451295327647,16070243672626155369,12463324448497203008,4674610029586339999,1005707399574134264,17961623001804698772,14492015779881941376,18199573692784279437,16134460106352856473,14127220880397959057,13262724808300405215,11093135127298830769,11491840390162152607,988]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w7,w14,w1,w3,w13,w0,w4],[w148,w3,w13,w0,w4,w5],[w1,w402,w3,w13,w0,w4,w5],[w1,w3,w13,w403,w0,w4,w5],[w404,w1,w3,w13,w0,w4,w5],[w405,w1,w3,w13,w0,w4,w5],[w1,w29,w3,w13,w0,w4,w5],[w10,w1,w3,w13,w0,w4,w5],[w1,w3,w13,w0,w4,w11,w5],[w8,w1,w3,w13,w0,w4,w5],[w1,w32,w3,w13,w0,w4,w5],[w1,w3,w13,w0,w4,w5,w81],[w67,w1,w3,w13,w0,w4,w5],[w33,w1,w3,w13,w0,w4,w5],[w1,w3,w13,w0,w4,w406,w5],[w192,w1,w3,w13,w0,w4,w5],[w1,w3,w407,w13,w0,w4,w5],[w1,w3,w13,w0,w4,w5,w408],[w409,w1,w3,w13,w0,w4,w5],[w410,w1,w3,w13,w0,w4,w5],[w35,w1,w3,w13,w0,w4,w5],[w1,w3,w13,w46,w0,w4,w5],[w47,w1,w3,w13,w0,w4,w5],[w1,w3,w13,w0,w4,w5,w6],[w1,w3,w13,w0,w4,w6],[w7,w1,w3,w13,w0,w4,w5],[w7,w1,w3,w13,w0,w4],[w14,w1,w3,w2,w0,w60,w6],[w1,w3,w2,w0,w60,w5,w6],[w1,w3,w2,w0,w60,w6],[w1,w411,w2,w0,w4,w5],[w1,w3,w412,w0,w4,w5],[w14,w1,w3,w20,w0,w4,w5],[w14,w1,w3,w2,w0,w9,w5],[w14,w1,w3,w2,w0,w4,w40],[w14,w1,w3,w42,w2,w0,w4],[w1,w3,w2,w0,w413,w4,w5],[w120,w1,w3,w2,w0,w4,w5],[w14,w1,w3,w25,w0,w4,w5],[w14,w1,w3,w2,w24,w4,w5],[w8,w14,w1,w3,w2,w0,w6],[w1,w3,w414,w2,w0,w4,w5],[w1,w3,w2,w0,w415,w4,w5],[w416,w1,w3,w2,w0,w4,w5],[w417,w1,w3,w2,w0,w4,w5],[w14,w1,w3,w2,w0,w17,w5],[w14,w1,w3,w2,w0,w28,w5],[w1,w3,w2,w0,w222,w4,w5],[w14,w1,w3,w2,w51,w4,w5],[w7,w14,w1,w3,w2,w0,w6],[w418,w1,w3,w2,w0,w4,w6],[w1,w3,w2,w0,w222,w4,w6],[w14,w1,w3,w2,w51,w4,w6],[w14,w34,w1,w3,w2,w4,w6],[w149,w1,w3,w2,w0,w4,w5],[w7,w149,w1,w3,w2,w0,w4],[w7,w419,w1,w3,w2,w0,w4],[w1,w29,w158,w2,w0,w4,w5],[w10,w1,w3,w2,w125,w4,w5],[w1,w3,w2,w119,w27,w4,w5],[w1,w420,w3,w2,w0,w4,w5],[w30,w1,w3,w20,w0,w4,w5],[w1,w3,w2,w0,w421,w4,w5],[w422,w1,w3,w2,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 226 [2158837831583986335,18433408204362433610,15475718300810284553,11664109314110352463,17964816727867530743,3521536792103421197,14633617928396689360,16134706206569267156,10772407951248585792,4562094409928734303,16138354396686667741,17639239773187707472,17639257365357868301,17604816777418591005,1006131856264871404,16076157213331853184,8500367323036899328,16609061755917283807,14953638236462642128,15591327739487922684,2158577983041510899,1004605886263238601,12817241208962277237,1006792923994255646,1517133000231605397,15921849674403526045,17609265763338637599,11527840589724715591,6846983314133516036,2159519971642571734,16106284061679750923,17950778358396404145,16103497841958964943,16282341870662521281,1707921849419161387,17509143993666826547,17522357289207586697,1966980061431012381,28923612315894239]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_4 : List (List Nat) := [[w423,w1,w3,w2,w0,w4,w5],[w30,w1,w3,w2,w0,w9,w5],[w30,w1,w3,w2,w0,w4,w40],[w30,w1,w3,w42,w2,w0,w4],[w1,w3,w424,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w425,w5],[w426,w1,w3,w2,w0,w4,w5],[w427,w1,w3,w2,w0,w4,w5],[w30,w1,w3,w2,w0,w17,w5],[w1,w3,w2,w0,w428,w4,w5],[w1,w3,w2,w0,w4,w429,w5],[w30,w1,w93,w2,w0,w4,w5],[w30,w23,w1,w2,w0,w4,w5],[w430,w1,w3,w2,w0,w4,w5],[w30,w1,w3,w2,w0,w28,w5],[w431,w1,w3,w2,w0,w4,w5],[w1,w29,w159,w2,w0,w4,w5],[w193,w1,w3,w2,w0,w4,w5],[w1,w3,w159,w2,w0,w4,w6],[w432,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w223,w4,w6],[w1,w3,w2,w0,w4,w433,w5],[w224,w1,w3,w2,w0,w4,w6],[w8,w1,w3,w2,w0,w126,w5],[w35,w1,w3,w2,w0,w126,w5],[w1,w3,w434,w2,w0,w4,w5],[w55,w1,w3,w20,w0,w4,w5],[w435,w1,w3,w2,w0,w4,w5],[w1,w436,w3,w2,w0,w4,w5],[w1,w437,w3,w2,w0,w4,w5],[w55,w1,w3,w2,w0,w9,w5],[w438,w1,w3,w2,w0,w4,w5],[w1,w439,w3,w2,w0,w4,w5],[w55,w1,w3,w25,w0,w4,w5],[w55,w1,w3,w2,w45,w4,w5],[w55,w1,w3,w2,w24,w4,w5],[w8,w55,w1,w3,w2,w0,w6],[w440,w1,w3,w2,w0,w4,w5],[w1,w441,w3,w2,w0,w4,w5],[w1,w29,w127,w2,w0,w4,w5],[w442,w1,w3,w2,w0,w4,w5],[w7,w1,w3,w127,w2,w0,w4],[w443,w1,w3,w2,w0,w4,w5],[w7,w1,w3,w2,w0,w225,w4],[w1,w3,w2,w0,w4,w194,w5],[w7,w1,w3,w2,w226,w0,w4],[w1,w3,w2,w0,w227,w12,w5],[w1,w444,w3,w2,w0,w4,w5],[w56,w1,w3,w20,w0,w4,w5],[w1,w3,w2,w0,w445,w4,w5],[w446,w1,w3,w2,w0,w4,w5],[w447,w1,w3,w2,w0,w4,w5],[w56,w1,w3,w2,w0,w9,w5],[w1,w3,w2,w0,w4,w448,w5],[w449,w1,w3,w2,w0,w4,w5],[w56,w1,w3,w25,w0,w4,w5],[w56,w1,w3,w2,w45,w4,w5],[w56,w1,w3,w2,w24,w4,w5],[w1,w3,w2,w0,w4,w450,w5],[w56,w7,w1,w3,w2,w0,w12],[w451,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w128,w5],[w36,w1,w2,w0,w4,w11,w5],[w36,w33,w1,w2,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_4 : LevelN true s27_T 6 s27_d_6_4 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 42 [17745930989070056883,2743564498038813689,2158286396786972150,1156006949968535468,14708177944241626886]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_5 : List (List Nat) := [[w36,w1,w3,w2,w0,w4,w6],[w7,w36,w1,w3,w2,w0,w4],[w36,w3,w2,w0,w4,w128,w5],[w36,w3,w2,w0,w4,w5,w452],[w36,w3,w453,w2,w0,w4,w5],[w36,w2,w0,w4,w11,w5],[w36,w33,w2,w0,w4,w5],[w36,w3,w2,w0,w4,w12,w5],[w36,w3,w2,w0,w4,w5,w43],[w41,w36,w3,w2,w0,w4,w5],[w36,w3,w2,w0,w4,w5,w6],[w36,w3,w2,w0,w4,w6],[w7,w36,w3,w2,w0,w4,w5],[w7,w36,w3,w2,w0,w4],[w454,w1,w3,w20,w0,w4,w5],[w3,w20,w99,w0,w4,w5],[w61,w1,w3,w20,w0,w4,w5],[w61,w3,w20,w0,w4,w5],[w1,w20,w0,w4,w11,w5],[w33,w1,w20,w0,w4,w5],[w1,w3,w20,w0,w4,w455,w5],[w456,w1,w3,w20,w0,w4,w5],[w1,w3,w457,w20,w0,w4,w5],[w1,w3,w20,w0,w4,w5,w458],[w459,w1,w3,w20,w0,w4,w5],[w460,w1,w3,w20,w0,w4,w5],[w1,w3,w20,w0,w4,w12,w5],[w1,w3,w20,w0,w4,w5,w43],[w41,w1,w3,w20,w0,w4,w5],[w1,w3,w20,w0,w4,w5,w6],[w1,w3,w20,w0,w4,w6],[w7,w1,w3,w20,w0,w4,w5],[w7,w1,w3,w20,w0,w4],[w7,w1,w3,w2,w0,w89,w5],[w7,w1,w3,w2,w0,w89],[w109,w1,w2,w0,w4,w5],[w65,w1,w29,w2,w0,w4,w5],[w1,w29,w2,w0,w27,w4,w6],[w7,w1,w29,w2,w0,w27,w4],[w1,w29,w2,w0,w4,w17,w5],[w1,w29,w2,w0,w17,w5],[w33,w1,w29,w2,w0,w4,w6],[w7,w1,w29,w3,w2,w0,w12],[w461,w1,w3,w2,w0,w4,w5],[w23,w1,w29,w2,w0,w4,w5],[w1,w3,w462,w2,w0,w4,w5],[w150,w1,w3,w2,w0,w4,w5],[w48,w1,w29,w2,w0,w4,w5],[w7,w1,w29,w3,w2,w0,w6],[w150,w1,w3,w2,w0,w4,w6],[w48,w1,w29,w2,w0,w4,w6],[w1,w228,w3,w2,w0,w4,w5],[w7,w1,w228,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w463,w5],[w108,w1,w3,w2,w0,w4,w6],[w7,w108,w1,w3,w2,w0,w4],[w65,w10,w1,w2,w0,w4,w5],[w10,w1,w2,w0,w27,w4,w6],[w7,w10,w1,w2,w0,w27,w4],[w464,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w465,w4,w5],[w1,w3,w2,w0,w27,w28,w5],[w65,w1,w3,w2,w0,w27,w6],[w65,w1,w3,w2,w0,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_5 : LevelN true s27_T 6 s27_d_6_5 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 264 [17417887123058204152,698299963391333389,11212832903027351451,11201568548506914560,2159263931289427867,17295862661184085805,2157325629944971050,9015626096414244717,12654303482259306367,2198125509942713844,1978189059293172191,17904050694050543423,15933169035028190221,9799499977426317647,1006379554160664799,17406133278998650742,2157472569436938008,3323076116144512798,10321720313129335695,2161409877088385275,279750233655730014,16275743606961030128,16069006169180347895,2275433469542531025,17347335731838590448,17338240768424257037,2157325904822908429,18311056002184855534,4577312944422779487,17340531686829399684,17960104238642043795,4897349993211230373,17428686604921712411,17523986576000884210,17428816169822805789,16113630949180120568,2272032885682600177,16086046398450890882,16127141744832543473,7706414913271924961,13988377082040349055,16099557204643749365,17230195008544497377,17919699642610425336,17937588769850548087,140139066769862429,3114713279587623347,1153779]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_6 : List (List Nat) := [[w65,w1,w3,w2,w0,w6],[w1,w3,w2,w51,w27,w4,w5],[w1,w3,w2,w0,w229,w4,w5],[w7,w1,w3,w2,w0,w27,w6],[w1,w3,w2,w51,w27,w4,w6],[w34,w1,w3,w2,w27,w4,w6],[w1,w3,w2,w0,w229,w4,w6],[w466,w1,w3,w2,w0,w4,w6],[w1,w3,w2,w70,w27,w4,w5],[w1,w3,w2,w0,w151,w4,w5],[w7,w1,w3,w2,w52,w27,w4],[w7,w1,w3,w2,w70,w27,w4],[w7,w1,w3,w2,w0,w467,w4],[w7,w1,w3,w2,w0,w151,w4],[w1,w3,w2,w0,w4,w468,w5],[w160,w1,w3,w2,w0,w4,w6],[w7,w160,w1,w3,w2,w0,w4],[w10,w1,w2,w0,w4,w230,w5],[w49,w10,w1,w2,w0,w4,w6],[w7,w49,w10,w1,w2,w0,w4],[w49,w1,w3,w2,w0,w28,w5],[w1,w3,w2,w0,w231,w4,w5],[w7,w49,w1,w3,w2,w0,w6],[w1,w3,w2,w0,w231,w4,w6],[w232,w1,w3,w2,w0,w4,w5],[w7,w232,w1,w3,w2,w0,w4],[w58,w1,w3,w2,w0,w9,w5],[w58,w1,w3,w53,w2,w0,w5],[w58,w1,w3,w2,w0,w4,w40],[w58,w1,w3,w42,w2,w0,w4],[w10,w1,w3,w59,w0,w4,w5],[w1,w3,w59,w0,w4,w5],[w1,w3,w2,w0,w4,w469,w5],[w58,w1,w2,w0,w4,w11,w5],[w8,w58,w1,w2,w0,w4,w5],[w58,w1,w32,w2,w0,w4,w5],[w33,w58,w1,w2,w0,w4,w5],[w58,w1,w3,w2,w0,w4,w6],[w7,w58,w1,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w9,w40],[w1,w3,w42,w2,w0,w4,w9],[w8,w10,w1,w2,w0,w9,w5],[w10,w1,w3,w2,w0,w9,w6],[w7,w10,w1,w3,w2,w0,w9],[w10,w1,w3,w2,w0,w4,w44],[w54,w10,w1,w3,w2,w0,w4],[w1,w3,w2,w0,w9,w5,w40],[w1,w3,w2,w0,w9,w40],[w1,w3,w42,w2,w0,w9,w5],[w1,w3,w42,w2,w0,w9],[w10,w1,w32,w2,w0,w9,w5],[w10,w1,w3,w2,w0,w9,w44],[w54,w10,w1,w3,w2,w0,w9],[w1,w3,w2,w0,w9,w12,w5],[w1,w3,w2,w0,w9,w5,w6],[w1,w3,w2,w0,w9,w6],[w7,w1,w3,w2,w0,w9,w5],[w7,w1,w3,w2,w0,w9],[w1,w3,w2,w0,w4,w9,w44],[w54,w1,w3,w2,w0,w4,w9],[w470,w1,w3,w2,w0,w9,w5],[w471,w1,w3,w2,w0,w9,w5],[w1,w3,w2,w24,w9,w5],[w1,w3,w2,w0,w9,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_6 : LevelN true s27_T 6 s27_d_6_6 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 212 [3310148883208424243,17438746563843317520,2318776266780782637,12318243364187155954,16111610809033209009,16095501142210066673,2265361143244387842,3310197724615466833,207007450585554768,17600754397874160376,207060227194019608,1517146838279400955,13331464069626856159,12695079708151262715,207039964426343135,14249110905202341822,17587364766642745200,17667446713254351554,3403453822220071213,14049844211694513654,17351102361998913715,18235883434648775618,14365831836774818093,2512729513623773936,12356803579613470545,3313382281098349999,2211227813341277105,7074580119792266737,2512870250961642207,1955371075880661177,6855255085396719151,2512775699131202299,2534947366071643647,16076917236082357003,3311046087286662162,13970143311612982595,3665775262944124790,3312734936264048056,383907]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_7 : List (List Nat) := [[w41,w1,w3,w2,w0,w9,w5],[w1,w3,w2,w0,w472,w9,w5],[w1,w3,w2,w0,w9,w5,w44],[w1,w3,w2,w0,w9,w44],[w473,w1,w3,w2,w0,w9,w5],[w54,w1,w3,w2,w0,w9,w5],[w54,w1,w3,w2,w0,w9],[w1,w3,w53,w2,w0,w5,w40],[w1,w3,w53,w2,w0,w40],[w1,w3,w53,w42,w2,w0,w5],[w1,w3,w53,w42,w2,w0],[w10,w1,w32,w53,w2,w0,w5],[w1,w3,w42,w2,w0,w4,w40],[w10,w1,w32,w2,w0,w4,w40],[w8,w10,w1,w2,w0,w4,w40],[w103,w10,w1,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w12,w40],[w103,w1,w3,w2,w0,w4],[w8,w10,w1,w42,w2,w0,w4],[w10,w1,w3,w2,w0,w4,w80],[w1,w3,w2,w0,w4,w80],[w1,w3,w42,w2,w0,w4,w12],[w10,w152,w1,w2,w0,w4,w5],[w10,w1,w25,w0,w4,w5],[w10,w1,w2,w45,w4,w5],[w8,w10,w1,w2,w0,w12,w5],[w8,w10,w1,w2,w0,w5,w6],[w8,w10,w1,w2,w0,w6],[w10,w1,w2,w0,w474,w4,w5],[w10,w1,w2,w0,w4,w104,w5],[w10,w1,w32,w2,w0,w4,w43],[w10,w1,w32,w2,w0,w4,w6],[w10,w1,w2,w0,w4,w17,w5],[w10,w1,w2,w0,w17,w5],[w10,w33,w1,w2,w0,w4,w6],[w7,w10,w1,w3,w2,w0,w12],[w1,w3,w50,w2,w0,w4,w5],[w34,w10,w1,w3,w2,w4,w5],[w7,w10,w1,w3,w2,w0,w6],[w198,w1,w3,w2,w0,w4,w6],[w10,w1,w3,w50,w2,w0,w4],[w1,w3,w50,w2,w0,w4,w6],[w1,w3,w50,w2,w0,w4],[w10,w1,w79,w2,w0,w4,w6],[w10,w48,w1,w2,w0,w4,w6],[w10,w1,w3,w2,w51,w4,w6],[w34,w10,w1,w3,w2,w4,w6],[w64,w1,w3,w2,w0,w4,w5],[w10,w1,w3,w2,w52,w4,w5],[w7,w64,w1,w3,w2,w0,w4],[w10,w64,w1,w3,w2,w0,w4],[w64,w1,w3,w2,w0,w4],[w7,w475,w1,w3,w2,w0,w4],[w7,w10,w1,w3,w2,w52,w4],[w7,w10,w1,w3,w2,w70,w4],[w476,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w477,w5],[w1,w3,w2,w0,w28,w11,w5],[w1,w3,w2,w0,w4,w478,w5],[w1,w3,w2,w479,w0,w4,w5],[w66,w3,w2,w0,w480,w4,w5],[w481,w66,w3,w2,w0,w4,w5],[w66,w3,w2,w0,w4,w5,w482],[w483,w66,w3,w2,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_7 : LevelN true s27_T 6 s27_d_6_7 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 285 [16959910988221381679,3665661810196624095,1454082424726302206,16085745387309253343,3311908102935016514,4818600847291375476,8944957425950114553,863357281871196351,3313878429651039791,12392678217591480292,2679062691591667627,3831983568694538437,12345824486670750431,14407789105048108971,14663452609163449055,2487444881242107664,14434845656209773279,12377349708348114416,18064689351769281247,16137855410087384365,1544980598092591202,10746559560810417,17749494715129467615,16088597242186806573,8133361486354572912,6209896894080298487,14371232113367605983,17633953052869129601,1368354868152509997,2056846367530023855,16586191603777404287,17398213532415124191,2447644564758931245,14798715610624110072,6365089503187754839,8277465679422218014,16129064329505353208,1402358845771070066,17898113260733279731,17474484621537134381,17498730524208772909,16586191603776594221,8277588824808414995,15761105021582192127,2895235856341007031,16078838991121690097,8277512958361598242,9430316815221927410,18262905163200412659,2868074841888637485,3312327985227554579,7506920870540140360,911747961615516383,18082246192513757708,3388993389343211531,2]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_8 : List (List Nat) := [[w66,w3,w2,w46,w0,w4,w5],[w66,w3,w2,w0,w4,w5,w43],[w47,w66,w3,w2,w0,w4,w5],[w41,w66,w3,w2,w0,w4,w5],[w484,w1,w3,w25,w0,w4,w5],[w3,w25,w129,w0,w4,w5],[w110,w1,w3,w25,w0,w4,w5],[w110,w3,w25,w0,w4,w5],[w1,w3,w200,w25,w0,w4,w5],[w1,w3,w25,w0,w202,w4,w5],[w203,w1,w3,w25,w0,w4,w5],[w201,w1,w3,w25,w0,w4,w5],[w1,w3,w485,w25,w0,w4,w5],[w1,w3,w25,w0,w4,w5,w486],[w487,w1,w3,w25,w0,w4,w5],[w488,w1,w3,w25,w0,w4,w5],[w1,w3,w25,w46,w0,w4,w5],[w1,w3,w25,w0,w4,w5,w43],[w47,w1,w3,w25,w0,w4,w5],[w41,w1,w3,w25,w0,w4,w5],[w1,w3,w2,w46,w45,w4,w5],[w47,w1,w3,w2,w45,w4,w5],[w489,w1,w3,w2,w45,w4,w5],[w1,w3,w2,w490,w45,w4,w5],[w491,w1,w3,w2,w45,w4,w5],[w1,w3,w2,w24,w4,w5,w43],[w41,w1,w3,w2,w24,w4,w5],[w492,w1,w3,w2,w24,w4,w5],[w1,w3,w2,w24,w4,w5,w85],[w1,w3,w2,w24,w4,w85],[w90,w1,w3,w2,w24,w4,w5],[w90,w1,w3,w2,w24,w4],[w8,w113,w1,w2,w0,w12,w5],[w1,w3,w2,w0,w493,w4,w5],[w8,w1,w3,w2,w0,w133,w5],[w8,w1,w3,w2,w46,w0,w6],[w1,w3,w2,w0,w4,w494,w5],[w8,w23,w1,w2,w0,w4,w5],[w495,w1,w3,w2,w0,w4,w5],[w8,w1,w3,w2,w0,w28,w5],[w496,w1,w3,w2,w0,w4,w5],[w8,w1,w111,w2,w0,w4,w5],[w8,w1,w3,w2,w0,w92,w5],[w8,w41,w1,w3,w2,w0,w6],[w8,w34,w1,w3,w2,w0,w5],[w1,w3,w2,w0,w17,w6],[w8,w91,w1,w3,w2,w0,w6],[w8,w48,w1,w2,w0,w6],[w8,w1,w3,w2,w51,w0,w6],[w8,w34,w1,w3,w2,w0,w6],[w1,w3,w2,w0,w4,w207,w5],[w233,w1,w3,w2,w0,w4,w6],[w208,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w234,w4,w6],[w1,w3,w2,w0,w4,w86,w5],[w1,w3,w2,w0,w86,w5],[w235,w1,w3,w2,w0,w4,w6],[w1,w3,w2,w0,w4,w104,w43],[w497,w1,w3,w2,w0,w4,w5],[w113,w1,w32,w2,w0,w4,w5],[w1,w3,w498,w2,w0,w4,w5],[w23,w1,w32,w2,w0,w4],[w112,w1,w32,w3,w2,w0,w4],[w34,w1,w32,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_8 : LevelN true s27_T 6 s27_d_6_8 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 218 [9364033121493200368,6980329959551006847,13271529587469594103,16129375931568259807,17609883478380371312,16133879576846653485,18123294107508006512,10583210596271970349,2240872860734129360,14424452993672359411,5573536530524462877,17839566278472838640,3310314148748822829,10583260908055895977,17318014150955173052,10583416440679688493,3039351005373935103,10583308987881446492,9192656050727207119,16094226747089726379,17460494308941756066,17946133328507887527,16134131387566184749,3139817891078994562,3312847423545597712,17514966440661278586,17908051491459463725,11736268676186431394,574228229172623498,9168913779437727951,15721499650688691696,11736155198612962687,15164429013982326271,17329067611767123447,2572363539865873197,5417250393936868063,3312031248354767355,12889152084791253883,17992689388092260280,13487706192152603437,12889122480118870751,305713896122]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_9 : List (List Nat) := [[w1,w3,w2,w0,w4,w499,w5],[w7,w236,w1,w3,w2,w0,w4],[w7,w1,w3,w2,w0,w12,w81],[w237,w1,w3,w2,w0,w12,w5],[w1,w3,w2,w0,w4,w500,w5],[w1,w3,w2,w0,w4,w501,w5],[w1,w3,w2,w0,w4,w209,w5],[w7,w1,w3,w2,w238,w0,w4],[w1,w3,w2,w0,w4,w502,w5],[w7,w239,w1,w3,w2,w0,w4],[w1,w3,w2,w0,w4,w503,w5],[w7,w240,w1,w3,w2,w0,w4],[w504,w1,w3,w2,w0,w4,w5],[w7,w1,w3,w2,w0,w241,w4],[w1,w3,w2,w0,w4,w210,w5],[w7,w1,w3,w2,w242,w0,w4],[w1,w3,w2,w0,w131,w12,w5],[w41,w1,w3,w2,w0,w4,w131],[w1,w3,w2,w0,w4,w505,w5],[w67,w7,w1,w3,w2,w0,w12],[w506,w1,w3,w2,w0,w4,w5],[w67,w1,w3,w2,w0,w4,w92],[w67,w1,w3,w2,w0,w52,w4],[w1,w3,w2,w0,w4,w507,w5],[w243,w1,w3,w2,w0,w4,w6],[w508,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w244,w4,w6],[w1,w3,w2,w0,w4,w509,w5],[w1,w245,w3,w2,w0,w4,w6],[w1,w3,w2,w0,w17,w12,w5],[w35,w1,w3,w2,w0,w17,w5],[w189,w1,w3,w2,w0,w17,w5],[w510,w1,w3,w2,w0,w17,w5],[w1,w3,w2,w199,w0,w17,w5],[w1,w3,w2,w0,w17,w511,w5],[w512,w1,w3,w2,w0,w17,w5],[w130,w1,w3,w2,w0,w17,w5],[w1,w513,w3,w2,w0,w4,w5],[w514,w1,w3,w2,w0,w4,w5],[w7,w107,w1,w3,w2,w0,w12],[w7,w1,w246,w3,w2,w0,w12],[w1,w3,w2,w0,w4,w12,w515],[w1,w3,w516,w2,w0,w4,w12],[w7,w113,w1,w3,w2,w0,w12],[w1,w3,w2,w0,w28,w12,w5],[w47,w7,w1,w3,w2,w0,w12],[w247,w7,w1,w3,w2,w0,w12],[w7,w137,w1,w3,w2,w0,w12],[w7,w1,w3,w161,w2,w0,w12],[w7,w1,w132,w3,w2,w0,w12],[w7,w1,w3,w2,w52,w12],[w7,w1,w3,w2,w70,w0,w12],[w7,w1,w3,w2,w70,w12],[w7,w1,w3,w2,w0,w28,w12],[w7,w1,w3,w2,w0,w28],[w35,w1,w93,w2,w0,w4,w5],[w35,w23,w1,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w211,w5],[w248,w1,w3,w2,w0,w4,w6],[w212,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w249,w4,w6],[w1,w3,w2,w0,w4,w133,w43],[w153,w1,w3,w2,w0,w4],[w112,w1,w3,w2,w46,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_9 : LevelN true s27_T 6 s27_d_6_9 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 106 [12683221966181818162,4517918619622104834,14177090555330789599,14347889640480504608,16424842104486261471,11284999983366917208,13281923663312399857,1093005868933066239,3314568515385306608,3311485889295363132,6985099700268116828,9286277493516590891,3110635779423666430,16083370415531155234,17562963158542187202,16130818528958725165,3314582117495471810,224497903001357]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_10 : List (List Nat) := [[w1,w3,w2,w0,w4,w214,w5],[w7,w250,w1,w3,w2,w0,w4],[w7,w1,w93,w2,w0,w4],[w1,w3,w2,w0,w4,w31,w5],[w1,w3,w2,w0,w31,w5],[w7,w23,w1,w3,w2,w0,w4],[w23,w217,w1,w2,w0,w4,w5],[w23,w1,w2,w0,w4,w31,w5],[w23,w1,w2,w0,w31,w5],[w23,w1,w155,w2,w0,w5],[w7,w23,w1,w2,w0,w4],[w1,w3,w2,w0,w4,w517,w5],[w7,w251,w1,w3,w2,w0,w4],[w518,w1,w3,w2,w0,w4,w5],[w7,w1,w3,w123,w2,w0,w4],[w41,w1,w3,w2,w0,w4,w28],[w519,w1,w3,w2,w0,w28,w5],[w520,w1,w3,w2,w0,w28,w5],[w1,w521,w3,w2,w0,w28,w5],[w1,w3,w2,w0,w28,w522,w5],[w523,w1,w3,w2,w0,w28,w5],[w524,w1,w3,w2,w0,w28,w5],[w41,w1,w3,w2,w0,w28],[w47,w1,w3,w2,w0,w4,w92],[w1,w3,w2,w0,w4,w525,w5],[w252,w1,w3,w2,w0,w4,w6],[w218,w1,w3,w2,w0,w4,w5],[w1,w3,w111,w2,w0,w4,w6],[w7,w34,w1,w3,w2,w0],[w1,w3,w526,w2,w0,w4,w6],[w1,w3,w2,w0,w527,w4,w6],[w528,w1,w3,w2,w0,w4,w6],[w529,w1,w3,w2,w0,w4,w6],[w1,w3,w2,w0,w530,w4,w6],[w531,w1,w3,w2,w0,w4,w6],[w34,w1,w79,w3,w2,w0,w4],[w204,w1,w3,w2,w0,w4,w6],[w1,w3,w2,w0,w532,w4,w6],[w1,w205,w3,w2,w0,w4,w6],[w48,w1,w3,w2,w0,w17,w6],[w533,w1,w3,w2,w0,w4,w6],[w1,w3,w2,w0,w534,w4,w6],[w34,w1,w3,w2,w51,w0,w4],[w535,w1,w3,w2,w0,w4,w6],[w1,w3,w206,w2,w0,w4,w6],[w77,w1,w2,w0,w4,w5],[w7,w1,w3,w536,w2,w0,w4],[w7,w1,w3,w2,w0,w537,w4],[w7,w538,w1,w3,w2,w0,w4],[w7,w539,w1,w3,w2,w0,w4],[w7,w1,w540,w3,w2,w0,w4],[w7,w541,w1,w3,w2,w0,w4],[w1,w132,w3,w2,w0,w52,w4],[w7,w542,w1,w3,w2,w0,w4],[w7,w1,w3,w2,w0,w543,w4],[w7,w544,w1,w3,w2,w0,w4],[w1,w3,w2,w70,w0,w52,w4],[w7,w545,w1,w3,w2,w0,w4],[w7,w1,w135,w2,w0,w52,w4],[w7,w1,w135,w2,w0,w4],[w7,w77,w1,w3,w2,w0,w4],[w7,w77,w1,w2,w0,w52,w4],[w7,w77,w1,w2,w0,w4],[w7,w546,w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_10 : LevelN true s27_T 6 s27_d_6_10 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 231 [3310745865640816114,4806099129142009645,16085737272802210294,3312066432615785938,3311725921774526333,16092873431803092909,3314036759476435922,3311770531855809773,2237460180601331549,3327580520922885631,6639399724096787167,2158724929791274485,3311802549848372703,16347941500461703022,14856807697599049209,3311657689324642108,3314402975008612334,16136947095576927247,17564086011220062706,13991609556835974957,16091130564700540402,3180605360008054258,16104641312974888738,17370035076908054770,13399017271429406509,2515275728004043578,12876811403041370847,3431528454903512050,16085501016458572511,4048164158849103026,14429149335535148925,16085664757984275961,16077387474449412530,2159422282411146738,4336386740214166444,17576192482825634015,14059444132124006413,3310622605495558839,14029473571114573823,17357631297759868864,1170371988883785773,12876640016435904287,2]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_11 : List (List Nat) := [[w7,w1,w3,w2,w0,w547,w4],[w7,w1,w3,w2,w70,w0,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_11 : LevelN true s27_T 6 s27_d_6_11 := levelStep_fast (nl := 456) (nx := s27_x_5) (decHints s27_P 3 [181035]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := (((s27_d_6_0 ++ (s27_d_6_1 ++ s27_d_6_2)) ++ (s27_d_6_3 ++ (s27_d_6_4 ++ s27_d_6_5))) ++ ((s27_d_6_6 ++ (s27_d_6_7 ++ s27_d_6_8)) ++ (s27_d_6_9 ++ (s27_d_6_10 ++ s27_d_6_11))))
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append (LevelN_append s27_l_6_0 (LevelN_append s27_l_6_1 s27_l_6_2)) (LevelN_append s27_l_6_3 (LevelN_append s27_l_6_4 s27_l_6_5))) (LevelN_append (LevelN_append s27_l_6_6 (LevelN_append s27_l_6_7 s27_l_6_8)) (LevelN_append s27_l_6_9 (LevelN_append s27_l_6_10 s27_l_6_11))))
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 706 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : List (List Nat) := [[w1,w3,w26,w0,w4,w5],[w1,w3,w2,w0,w156,w4,w5],[w100,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w175,w5],[w37,w1,w2,w0,w4,w11,w5],[w33,w37,w1,w2,w0,w4,w5],[w37,w1,w3,w2,w0,w4,w12,w5],[w35,w37,w1,w3,w2,w0,w4,w5],[w37,w1,w3,w2,w46,w0,w4,w5],[w37,w1,w3,w2,w0,w4,w5,w43],[w47,w37,w1,w3,w2,w0,w4,w5],[w41,w37,w1,w3,w2,w0,w4,w5],[w37,w1,w3,w2,w0,w4,w5,w6],[w37,w1,w3,w2,w0,w4,w6],[w7,w37,w1,w3,w2,w0,w4,w5],[w7,w37,w1,w3,w2,w0,w4],[w102,w1,w3,w2,w0,w4,w5],[w18,w1,w3,w2,w0,w136,w4,w5],[w1,w3,w2,w0,w136,w4,w5],[w157,w1,w3,w2,w0,w4,w5],[w18,w1,w3,w75,w2,w0,w4,w5],[w1,w3,w75,w2,w0,w4,w5],[w18,w1,w3,w2,w0,w4,w76,w5],[w1,w3,w2,w0,w4,w76,w5],[w548,w1,w3,w2,w0,w4,w5],[w18,w1,w3,w2,w0,w4,w5,w549],[w18,w1,w3,w550,w2,w0,w4,w5],[w14,w18,w3,w2,w0,w4,w5],[w18,w1,w2,w0,w4,w11,w5],[w8,w18,w1,w2,w0,w4,w5],[w18,w1,w32,w2,w0,w4,w5],[w18,w33,w1,w2,w0,w4,w5],[w18,w1,w3,w2,w0,w4,w12,w5],[w35,w18,w1,w3,w2,w0,w4,w5],[w18,w1,w3,w2,w46,w0,w4,w5],[w18,w1,w3,w2,w0,w4,w5,w43],[w47,w18,w1,w3,w2,w0,w4,w5],[w41,w18,w1,w3,w2,w0,w4,w5],[w18,w1,w3,w2,w0,w4,w5,w6],[w18,w1,w3,w2,w0,w4,w6],[w7,w18,w1,w3,w2,w0,w4,w5],[w7,w18,w1,w3,w2,w0,w4],[w14,w15,w3,w2,w0,w4,w5],[w15,w1,w3,w88,w2,w0,w4,w5],[w1,w3,w88,w2,w0,w4,w5],[w551,w15,w1,w3,w2,w0,w4,w5],[w15,w1,w3,w2,w0,w4,w71,w5],[w1,w3,w2,w0,w4,w71,w5],[w552,w1,w3,w2,w0,w4,w5],[w15,w1,w3,w2,w0,w4,w5,w553],[w554,w15,w1,w3,w2,w0,w4,w5],[w15,w1,w3,w2,w0,w27,w4,w5],[w49,w15,w1,w3,w2,w0,w4,w5],[w15,w1,w3,w2,w0,w4,w11,w5],[w8,w15,w1,w3,w2,w0,w4,w5],[w15,w1,w32,w3,w2,w0,w4,w5],[w15,w1,w3,w2,w0,w4,w5,w81],[w67,w15,w1,w3,w2,w0,w4,w5],[w33,w15,w1,w3,w2,w0,w4,w5],[w15,w1,w3,w2,w0,w4,w12,w5],[w15,w1,w3,w2,w0,w4,w5,w43],[w41,w15,w1,w3,w2,w0,w4,w5],[w15,w1,w3,w2,w0,w4,w5,w6],[w15,w1,w3,w2,w0,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 706) (nx := s27_x_6) (decHints s27_P 1144 [17648680003798057952,17620320931870667911,17717431379048264839,1086477397474184966,2953604826919806719,17955609817730446447,1096897468081000432,429935370123080959,7233981844582903552,11555844022208000,1306385563356504287,18041427006642647391,2393518010588958989,19299787659590418,8007978444190123407,7224980026507094265,18034961551084355684,2426503417789106445,4326926381502482,16092475896090539407,1040607262634566928,17802649038746613344,31385619281215600,17875032270774497024,10306770386753621797,17955578790371655095,4544285889357827872,16640902701355409656,18071607235745848304,1096890506929180518,144434148441813236,10106020321132317631,10363079578429909819,4138668829875615876,9707150071254199468,12432972703409859435,141565162825793416,8138323478302388464,8138481340803970831,10055195583083443983,1953161456453098331,14080769978275683163,16108121442642246346,6072168017889513232,18356464774447435258,1243594110535993117,17673812960150338372,16133565554363240354,11963255327182569632,6277447458442239913,13061652501171872275,11837836823186240683,15199967683439180106,17583817222232463604,8103675272811759389,434394240556964704,11464474091490702678,12065567672185517986,17375471694874883146,16070626896374898460,12987048308670395777,7161661545957571331,12884580890637372922,13028699264405567859,11592165678444057523,4544731512453024324,4694445237536535621,15849297662621795680,5602308866242266575,6866290478642231070,17296020664607562741,7364323547156929037,2158701252407803747,4268005442929245096,16169717520737000239,1006449921390473299,17451224148817690490,11473829814762174989,266757599325828021,17987622764469614576,11592042198687915845,17532436443478045945,3388109001017589916,17680183116794323563,7574479899722917161,18203795043570244303,9940095164170460964,5301263742144412463,7240541214024358390,2468294071090798356,16797848612619784671,11462716109820872258,1306382334067549210,358264199217803812,13165915931940292767,11743063052039884279,13078980197894123647,17450497698539719923,7771539439590328861,4268123531150340735,4285770967045239736,1514445431661075359,2157710184975364386,3437088533483483546,6596519650521758203,18198865680042729695,1960107845189799931,4286574442976321163,717273722086719262,7208561268496813727,4630905440330840438,15204047750203590212,7708489060892034175,17375471250816972288,17529206373548497693,7224929448954379037,16115292359337413732,4855838561231937968,2458630436842170564,5351315256759354433,10127555626124020807,6863809636057608484,17337484125716665086,17715949131706444573,17531138956581128989,1316722369990881532,4615096638990316068,14033743384600768786,4968527979237733640,2456484194439971295,18419571047241032257,11741361277094952853,13239088529303009208,16078425660817422006,9181550647742741185,18433106194196199093,16126297328253381389,2516110785]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w7,w15,w1,w3,w2,w0,w4,w5],[w7,w15,w1,w3,w2,w0,w4],[w14,w1,w3,w22,w2,w0,w4,w5],[w14,w1,w22,w2,w0,w4,w5],[w1,w3,w22,w2,w0,w4,w5],[w1,w22,w2,w0,w4,w5],[w14,w1,w39,w3,w2,w0,w4,w5],[w14,w1,w39,w2,w0,w4,w5],[w1,w39,w2,w0,w4,w5],[w14,w1,w3,w13,w0,w4,w5],[w1,w3,w13,w0,w4,w5],[w14,w1,w3,w2,w0,w4,w60,w5],[w1,w3,w2,w0,w4,w60,w5],[w555,w1,w3,w2,w0,w4,w5],[w14,w1,w3,w2,w0,w4,w5,w138],[w14,w1,w3,w2,w0,w139,w4,w5],[w14,w1,w29,w3,w2,w0,w4,w5],[w14,w10,w1,w3,w2,w0,w4,w5],[w14,w1,w3,w2,w0,w4,w11,w5],[w8,w14,w1,w3,w2,w0,w4,w5],[w14,w1,w32,w3,w2,w0,w4,w5],[w14,w1,w3,w2,w0,w4,w5,w81],[w67,w14,w1,w3,w2,w0,w4,w5],[w14,w33,w1,w3,w2,w0,w4,w5],[w35,w14,w1,w3,w2,w0,w4,w5],[w14,w1,w3,w2,w46,w0,w4,w5],[w47,w14,w1,w3,w2,w0,w4,w5],[w14,w1,w3,w2,w0,w4,w5,w6],[w14,w1,w3,w2,w0,w4,w6],[w7,w14,w1,w3,w2,w0,w4,w5],[w7,w14,w1,w3,w2,w0,w4],[w30,w1,w3,w158,w2,w0,w4,w5],[w1,w3,w158,w2,w0,w4,w5],[w30,w1,w556,w3,w2,w0,w4,w5],[w30,w1,w3,w2,w0,w125,w4,w5],[w1,w3,w2,w0,w125,w4,w5],[w30,w1,w3,w2,w119,w0,w4,w5],[w1,w3,w2,w119,w0,w4,w5],[w30,w1,w3,w2,w0,w4,w5,w557],[w30,w1,w3,w2,w0,w4,w558,w5],[w30,w1,w29,w3,w2,w0,w4,w5],[w30,w1,w3,w2,w0,w27,w4,w5],[w30,w49,w1,w3,w2,w0,w4,w5],[w30,w10,w1,w3,w2,w0,w4,w5],[w30,w1,w32,w3,w2,w0,w4,w5],[w30,w1,w3,w2,w0,w4,w5,w81],[w67,w30,w1,w3,w2,w0,w4,w5],[w30,w33,w1,w3,w2,w0,w4,w5],[w30,w1,w3,w2,w46,w0,w4,w5],[w30,w1,w3,w2,w0,w4,w5,w43],[w47,w30,w1,w3,w2,w0,w4,w5],[w30,w41,w1,w3,w2,w0,w4,w5],[w1,w3,w159,w2,w0,w4,w5],[w1,w3,w2,w0,w223,w4,w5],[w224,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w126,w5],[w55,w1,w29,w3,w2,w0,w4,w5],[w55,w1,w3,w2,w0,w27,w4,w5],[w49,w55,w1,w3,w2,w0,w4,w5],[w10,w55,w1,w3,w2,w0,w4,w5],[w55,w1,w3,w2,w0,w4,w11,w5],[w8,w55,w1,w3,w2,w0,w4,w5],[w55,w1,w3,w2,w0,w4,w12,w5],[w35,w55,w1,w3,w2,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 706) (nx := s27_x_6) (decHints s27_P 1059 [2393014349459103217,15122840991265546002,2157704460586751472,16121494640002895659,14101297342983814064,12745058523999431928,18136241489225234619,1942257344912014093,17430167213967220208,7801427653415944218,4877196997556474988,7823285520799551967,7258471397821586937,16093267387250162532,2158714014892906961,6964471189676619197,12615182055615976198,13527489143629487605,13496079424827406020,15122901479666174900,2158647118230542681,16629988872668706078,10728101613615945942,2159161421640098271,12611603948694900094,16472837581816586049,13699378385992227569,14852296064793841476,11235951056208042484,18311065992288946612,13262900489571142239,5311040601441651017,17791487479895679131,17955603195155577241,2158616064080559901,17602740733775290207,4917119296898811113,10713136342247334367,5328285316577959412,14668757023191658975,18301869062428237305,17428733456321174772,18253053919043210429,12677384460698469332,2318774377799233017,207072072076287897,3312119209368875989,13599072884193681280,17571641530604450780,16131944429939310637,10453663544838971138,4413859673094854191,14852293981201366063,3311065789950915039,7233982540367671153,14631626514416422992,17875595389644792729,17672199782460574903,17965104422505980205,2455803839614595373,17847548671240192753,15122826198622641949,16937469690361290230,2318773940769240082,17319081364910982813,17639776066159259693,12317445857071849773,757131412828869837,14637312266580599519,17642010272173386489,17313282683738185580,17610234940873555229,17448248938617308489,16088617577968853549,3310622879852203217,16123160456713278594,2158843661846366498,2157804467061382974,17946581929141854030,16275811837780373332,16275781412253015541,9308368394611793398,3313280292608877075,15122956455565982146,16275966137498295031,6899266103901544335,8897835194116025847,14663522960727567211,13772815951784522948,1039020859008428022,3312221011166027596,3310627263912009475,3417983596976095523,3687869433623221692,10116761292271463921,16786798162734448411,18226594751429327455,13094320945543438213,9005144595204978869,17897039436067659659,4901122287703174021,16117272532786045795,6139214727559903424,6317073492869910005,17924571785894191961,17775953419681762317,7146642388969372685,17961687982085394512,13897846908944370701,16094754511176601084,3311558616916835776,7364590102248400755,3750925867613757971,3665653097365192927,10605401392076943432,3665724793801383183,5490696362950582026,3311003308196229205,4629773942737002467,1441788356278279970,16074266459127366367,3311908102097421634,3311316993212268404,2748393464103113636,3310445690391105014,10770935812416673220,3311835004739122485,2748394037960700388,2166742554784367878,1350905161412960147,12046299945768068706,5719877427571585809,1320362906024218101,1636537451794194283,1007205772090539535,4984919703971297853,1108186641124661143,16069218601229431614,5891260623370980418,17370530195122236913,1360362321302885677,14208277060374319365,5971704924677817872,7124469566561136126,16077769586683877648,3595658424930]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w55,w1,w3,w2,w0,w4,w6],[w1,w3,w127,w2,w0,w4,w5],[w1,w3,w2,w0,w225,w4,w5],[w1,w3,w2,w226,w0,w4,w5],[w1,w3,w2,w0,w4,w227,w5],[w56,w1,w29,w3,w2,w0,w4,w5],[w56,w1,w3,w2,w0,w27,w4,w5],[w56,w49,w1,w3,w2,w0,w4,w5],[w56,w10,w1,w3,w2,w0,w4,w5],[w56,w1,w3,w2,w0,w4,w11,w5],[w56,w8,w1,w3,w2,w0,w4,w5],[w56,w1,w3,w2,w0,w4,w12,w5],[w56,w35,w1,w3,w2,w0,w4,w5],[w56,w7,w1,w3,w2,w0,w4],[w36,w1,w3,w2,w0,w4,w5],[w36,w3,w2,w0,w4,w5],[w1,w3,w20,w0,w4,w5],[w1,w3,w2,w0,w4,w89,w5],[w1,w29,w2,w0,w27,w4,w5],[w1,w29,w2,w0,w4,w11,w5],[w33,w1,w29,w2,w0,w4,w5],[w1,w29,w3,w2,w0,w4,w12,w5],[w1,w29,w3,w2,w0,w4,w5,w43],[w41,w1,w29,w3,w2,w0,w4,w5],[w1,w29,w3,w2,w0,w4,w5,w6],[w1,w29,w3,w2,w0,w4,w6],[w7,w1,w29,w3,w2,w0,w4,w5],[w7,w1,w29,w3,w2,w0,w4],[w108,w1,w3,w2,w0,w27,w4,w5],[w108,w1,w3,w2,w0,w4,w5],[w10,w1,w2,w0,w27,w4,w5],[w35,w1,w3,w2,w0,w27,w4,w5],[w1,w3,w2,w46,w0,w27,w4,w5],[w47,w1,w3,w2,w0,w27,w4,w5],[w1,w3,w2,w0,w4,w559,w5],[w65,w1,w3,w2,w0,w27,w4,w5],[w65,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w560,w27,w4,w5],[w561,w1,w3,w2,w0,w27,w4,w5],[w1,w3,w2,w0,w27,w4,w5,w6],[w1,w3,w2,w0,w27,w4,w6],[w7,w1,w3,w2,w0,w27,w4,w5],[w7,w1,w3,w2,w0,w27,w4],[w160,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w230,w5],[w49,w10,w1,w2,w0,w4,w5],[w35,w49,w1,w3,w2,w0,w4,w5],[w49,w1,w3,w2,w46,w0,w4,w5],[w47,w49,w1,w3,w2,w0,w4,w5],[w49,w1,w3,w2,w0,w4,w5,w6],[w49,w1,w3,w2,w0,w4,w6],[w7,w49,w1,w3,w2,w0,w4,w5],[w7,w49,w1,w3,w2,w0,w4],[w10,w58,w1,w3,w2,w0,w4,w5],[w58,w1,w3,w2,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 706) (nx := s27_x_6) (decHints s27_P 1132 [7858202465012674849,1095028777450149809,1109694264934273822,5719959946708528638,16104043189043531250,6316246660118893410,17439732385152193369,7008882011168265773,16324719594269855841,16078244378194082097,5050252417043724130,3614043940558537988,6855078305108353759,12853661759081150653,15050936293777540360,4479244848345787898,3310202153236313375,18266395593995649718,16586177805359928017,8277340494005924354,17300347012349317616,15128561876545447725,7124479480654230239,2842579949069701690,7124449493078536927,16079454707087711013,1613173907632629602,5906315742131648690,7252182571430592512,4616789077766566774,5311040601431476656,3312877579957214023,8277400591280308391,17099849837287419917,5714631280479024365,9079400744401166145,17109881830200410847,5725063447585937389,1510257146296721265,3310514578679825119,18051235576555954056,9430476244555849473,17599924059392901629,17749494280989368065,16730300732229385985,4573926418176407008,16087967907006983668,3311433113458832018,3312190780854892377,11037746815476561785,3313403438476989151,7234167545829318601,15050927713480003807,13835994252906127278,2458563936709898465,11213911257617657857,15050923932860305408,3312716318316138511,17340879399073013530,11172883053768808493,4084544199061659,1012730339849405237,11178481965539786905,11034375855999688603,2446759577206518303,9430268732734571039,6980309358632898034,11736101696587705850,10583239419365368309,11736109990345380086,1114972910941860598,9956878631163523610,17690947773593658079,16098998616568334637,2310946373529106050,16070429926295743984,13793266411976391586,17925467770133340035,17905182382590209549,9779488021167418893,15721488128667665163,2055922014639808735,16076982252969510940,12834977598905715874,3311759340490731000,11736136475893437401,17446693284514815772,16107998776489986605,4674608423955971442,13957746919574729149,13588168483345118655,2025265997249098161,4471497400079258335,13961635700620073755,5000196622922690033,16084043575622426534,10723902292023787954,6493631779498044916,6608291442288811806,14173636552512889055,18179742165950979927,13381003231735821023,10828420285694086644,6454985242869867237,17531107220357690699,5072367294204169005,12096914331610527059,17375473759833556147,16071708762877951501,3311470335181018290,1524403279427198907,1995903024461903137,16090223624034578722,17776467352415500512,6570180222727515096,16203805794216632075,17632921835916883896,17632494904168877101,14042008902112619309,16110712096864203298,2455787545394746562,17400833598107372529,17632929118568942637,10032663146140769805,16076489671646428815,16203770500192712370,3119617938681623993,459367388361723467,3311100749218188794,5282263866860975276,16126314925036398068,3310256109965409248,18067894123258446044,18229446024451702285,16072150332736541217,558461484415323360,16126842695415963248,17920631384707038914,81662656278133549,13166323185971552002,16000717394066288118,17449266917814273976,9862335618038578477,3255539344360615416,15194883600736398832,14038528295890509586,2025436955251618239,3797015735866285915,13754239475518799100,17674091053506752737,16108581984592162093,7225423813544008146,16079836338962348884,15194916882594679762,8379989741191435084,18434042434552713951,12998365845327405]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_3 : List (List Nat) := [[w10,w1,w3,w2,w0,w4,w9,w5],[w10,w1,w3,w2,w0,w9,w5],[w1,w3,w2,w0,w4,w9,w5],[w1,w3,w2,w0,w9,w5],[w562,w1,w3,w2,w0,w4,w5],[w10,w1,w3,w53,w2,w0,w5],[w10,w1,w3,w2,w0,w4,w5,w40],[w10,w1,w3,w2,w0,w4,w40],[w1,w3,w2,w0,w4,w40],[w10,w1,w3,w42,w2,w0,w4,w5],[w10,w1,w3,w42,w2,w0,w4],[w1,w3,w42,w2,w0,w4],[w10,w1,w2,w0,w4,w11,w5],[w8,w10,w1,w2,w0,w4,w5],[w10,w1,w32,w2,w0,w4,w5],[w10,w33,w1,w2,w0,w4,w5],[w10,w1,w3,w2,w0,w4,w12,w5],[w10,w1,w3,w2,w0,w4,w5,w43],[w41,w10,w1,w3,w2,w0,w4,w5],[w10,w1,w3,w2,w0,w4,w5,w6],[w10,w1,w3,w2,w0,w4,w6],[w7,w10,w1,w3,w2,w0,w4,w5],[w7,w10,w1,w3,w2,w0,w4],[w96,w1,w3,w2,w0,w4,w11,w5],[w96,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w253,w0,w4,w11,w5],[w1,w3,w2,w253,w0,w4,w5],[w254,w1,w3,w2,w0,w4,w11,w5],[w254,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w46,w0,w4,w11,w5],[w1,w3,w2,w0,w4,w11,w5,w43],[w47,w1,w3,w2,w0,w4,w11,w5],[w41,w1,w3,w2,w0,w4,w11,w5],[w1,w3,w2,w0,w4,w563,w11,w5],[w564,w1,w3,w2,w0,w4,w11,w5],[w66,w1,w3,w2,w0,w4,w5],[w66,w3,w2,w0,w4,w5],[w1,w3,w25,w0,w4,w5],[w1,w3,w2,w0,w45,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_3 : LevelN true s27_T 7 s27_d_7_3 := levelStep_fast (nl := 706) (nx := s27_x_6) (decHints s27_P 1078 [6116696702074424149,3310339289293120223,16347941500461703022,16957555435623493465,12550957473572806325,16348011869163479775,8454922667616972637,17345436818343865845,17347512481876016685,13744623525630623570,13744617405109623632,8210870311113649056,13065139344479620619,12732787611889692848,17500730809857814000,13068796410116121126,3419691233181892285,17667497290791726581,17667521480003395373,16995436406516942637,13104170572925744501,3312220416491042653,3312128194738577327,3314071943882078143,278941968207372271,1007211227486633457,2460406515735307774,16095830845890097429,17658348010096787424,8133323565103938861,3476204242777202513,279029928959411167,8133244800698736470,16101869600239848273,16117870628991096579,10393729048138371843,6149897147945800965,4480506959675478303,17672193042114405087,5845410617515671613,4465886238269067551,12699580177543099792,16221904221239006556,900177727862589424,6637791828574600319,2692120983406859717,2441267043724556094,16099841760191969054,17388466317624814851,17709830867020775485,12489185720249195821,16347871131674827477,12521684132679038301,4464603616448445613,18066082350609194976,15879601155968292147,9156627033756135658,2169714618538942379,12345280647804933549,1229504548886098933,1242420783355714263,369029078283410103,17356685167870301488,12821993724097531377,6323248146882580656,16068856371199688176,1432021537027653488,17090596809069625348,3310991212139213023,16158345932611717982,1431876362246779103,13192133342242332853,9312880885626171568,3310148959677124080,13988901988377812974,16071377719952083895,4543555814950963475,2701228756223792095,382539821599380770,6120637478570448208,6706950291145971093,1005693458705149957,16103994023864229783,1242426165782393330,16136747043805008863,4465779584484310002,14928857752949182625,1306381385627079389,4464777929120674341,17375977481165856689,2174665459757949501,16100102550412702431,823646304034338544,3620317065924309727,4464232571888788191,4674582541546807122,17895948087972531703,8159942773115186221,16071952349215007711,1307133557927180579,17852899995412014047,17345552122155061037,18312726603893908029,233608417371091517,16078763200809499772,16347938604866122275,17866025304979090930,9092190524774514445,1005200677358722827,1954138986301677444,1012179815533818591,4923950623021274079,5281113712426890084,14146919483802255463,17356685588164291658,18010140532132482553,11461091870515437325,14347362446644303226,7255032872068723137,11236726951046778950,13766924764591437146,12614019371524419807,1514110932950773705,2545446337445576178,3737729375650701093,7363391041872142871,7222479991895236515,4769103301144744481,3405763909828690479,9364142526458638146,9456983631598667807,4464258292609400308,2198317234655196323,4463599058943942203,3737956071121346499,17424501583856788415,2104375036618937405,2241985770226954719,17428177251214684627,16154761468885940013,7223199049229549045,16090601920621134815,4465956608035125315,4890843490677890996,4481643771194523133,1007008279464900127,3752588736452650207,11124446977751789616,6043712748502671866,2455389044139614096,308401]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_4 : List (List Nat) := [[w1,w3,w2,w45,w4,w5],[w1,w3,w2,w24,w0,w4,w5],[w1,w3,w2,w24,w4,w5],[w8,w1,w3,w2,w0,w12,w5],[w8,w1,w3,w2,w46,w0,w4,w5],[w8,w1,w3,w2,w0,w4,w5,w43],[w47,w8,w1,w3,w2,w0,w4,w5],[w8,w41,w1,w3,w2,w0,w4,w5],[w8,w1,w3,w2,w0,w5,w6],[w8,w1,w3,w2,w0,w6],[w233,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w234,w4,w5],[w235,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w104,w5],[w1,w32,w3,w2,w0,w4,w12,w5],[w35,w1,w32,w3,w2,w0,w4,w5],[w1,w32,w3,w2,w0,w4,w43],[w1,w32,w3,w2,w0,w4,w6],[w236,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w12,w5,w81],[w35,w1,w3,w2,w0,w4,w5,w81],[w1,w3,w2,w238,w0,w4,w5],[w239,w1,w3,w2,w0,w4,w5],[w7,w1,w3,w2,w0,w4,w81],[w237,w1,w3,w2,w0,w4,w5],[w240,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w241,w4,w5],[w1,w3,w2,w242,w0,w4,w5],[w1,w3,w2,w0,w4,w131,w5],[w67,w1,w3,w2,w0,w4,w12,w5],[w67,w35,w1,w3,w2,w0,w4,w5],[w67,w41,w1,w3,w2,w0,w4],[w67,w7,w1,w3,w2,w0,w4],[w243,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w244,w4,w5],[w1,w245,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w17,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_4 : LevelN true s27_T 7 s27_d_7_4 := levelStep_fast (nl := 706) (nx := s27_x_6) (decHints s27_P 1059 [17983528480333230560,1008334484817043213,17789463779142197215,13123376485196906813,16110705499294527972,13636419822158844755,9128777812967449789,15526931172556812477,1402285293402356699,12733770404592034343,12733457215647899504,16136131345452441088,1008615959789533011,13619148116399939567,16992609948812541152,17801334574800636785,18038006644740162877,15795210052803736893,17500947845803259867,17356690435287662257,6186627839815430383,16137228436941591519,6043559188276050995,17574521252037390605,4890859983441229117,17302866418353152253,233127346942510653,6121295958176326623,4463929128621323231,4967756690956207893,16110519308697678815,7367308818645128787,9300751488503922163,17658487661016715656,1096050106406461264,17565537079645829253,4392485134301674576,3712723060045111100,4465468679684043752,14933462442266716310,7196530052234687999,6810867089162879946,5835367552398070751,4379255810396273710,16113991617142316860,5648603786198532097,4914821601570154003,1161350318834914127,4470104132090397151,2314269670655371689,16077308641584689433,135004498470113651,8349435381261798003,16357600710634977139,16073753374225793024,2158352181339624563,4463071636813538368,4620123671467393169,1545824939288829434,1383505524979593472,4463180746450852657,1299155717610208119,1513736484966342492,5773036453650888466,4463720521353092188,4464951412441354647,134932195546464758,4463484040151765526,1230379011897422103,18092049904898535955,7070963074427332658,3983797014220482065,1005523176476406751,16662752870448112892,2851377264849272307,9231807498100948466,2160076720014648420,87582964294253184,1172734945696817680,4463949767316994561,2159759553858713928,397406512672101776,18014925863248859664,16078513750572980029,4052669155122215425,7370456565675188002,12690575310465470772,3467828415001237882,17445631796455342559,2567489189836605,3983797035695317094,17865786466542978015,16078416022688036852,5065707216642635651,16069072297634971142,2393808198216883713,2161448406004658706,17302260379717756144,2171077691102658682,4463755673583089431,7233908129557241784,18014712944040882176,10923343442266226973,2558873491278937586,649582939670589218,4463088088125440991,9502439156418244617,1287767345252603181,9502358484048485874,4463730386859401495,1527427206911750808,2158088296470844383,7072359519162195761,4464039837414006266,1243643604985984057,5845097348502688735,1338134859286668388,5845103433229655900,17298611325533499873,16096179486776715581,1906731144399947281,2157242928099221297,1590297838486675297,14308463399242644977,5315446989573967052,1431927175716324934,14743801268020992460,10655407646268103884,13912067401348365817,3691192605114359577,1]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_5 : List (List Nat) := [[w1,w3,w2,w0,w17,w5],[w33,w1,w3,w2,w0,w4,w12,w5],[w35,w33,w1,w3,w2,w0,w4,w5],[w33,w1,w3,w2,w0,w4,w6],[w107,w1,w3,w2,w0,w4,w12,w5],[w107,w1,w3,w2,w0,w4,w5],[w1,w246,w3,w2,w0,w4,w12,w5],[w113,w1,w3,w2,w0,w4,w12,w5],[w113,w1,w3,w2,w0,w4,w5],[w35,w1,w3,w2,w0,w12,w5],[w1,w3,w2,w46,w0,w4,w12,w5],[w47,w1,w3,w2,w0,w4,w12,w5],[w7,w1,w3,w2,w0,w12,w5],[w7,w1,w3,w2,w0,w12],[w1,w3,w2,w0,w4,w565,w12,w5],[w247,w1,w3,w2,w0,w4,w12,w5],[w35,w255,w1,w3,w2,w0,w4,w5],[w255,w1,w3,w2,w0,w4,w5],[w35,w1,w3,w256,w2,w0,w4,w5],[w1,w3,w256,w2,w0,w4,w5],[w35,w1,w566,w3,w2,w0,w4,w5],[w35,w1,w3,w2,w0,w4,w5,w567],[w35,w1,w3,w2,w0,w4,w568,w5],[w35,w1,w3,w2,w0,w4,w5,w43],[w35,w41,w1,w3,w2,w0,w4,w5],[w248,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w249,w4,w5],[w1,w3,w2,w0,w4,w133,w5],[w1,w3,w2,w46,w0,w4,w43],[w1,w3,w2,w46,w0,w4,w6],[w250,w1,w3,w2,w0,w4,w5],[w1,w93,w2,w0,w4,w5],[w23,w1,w3,w2,w0,w4,w5],[w23,w1,w2,w0,w4,w5],[w7,w1,w3,w2,w0,w4,w43],[w112,w1,w3,w2,w0,w4,w5],[w251,w1,w3,w2,w0,w4,w5],[w1,w3,w123,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w28,w5],[w1,w3,w2,w0,w28,w5],[w47,w41,w1,w3,w2,w0,w4],[w47,w7,w1,w3,w2,w0,w4],[w252,w1,w3,w2,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_5 : LevelN true s27_T 7 s27_d_7_5 := levelStep_fast (nl := 706) (nx := s27_x_6) (decHints s27_P 1033 [16086519815570044664,16133012218351710913,16277131190293756819,6098682611168494977,9358858643368566616,4466888991913143489,17573338482373550057,1806956366822217277,8260691468801385439,5277639780541742577,10655261294256320801,10826083687541759766,1287899692522353425,9929896078410117607,5783811859221451008,14295329722372848132,10683369834426799688,13074948677233297604,17307881883798728861,10792100211583834685,16115379639880507147,6823152654085675281,9587588636482883893,10456783913446085087,16191979143195612565,11609716578591169393,17379306055673713119,12765914796947376701,11808194646712745405,3310567917865481000,17887733068618005367,3169183916673072123,4463668387410191327,11808432828481450666,13665011966895062971,16878913883608167135,3169139123695116075,11813702543362355890,2158318035851014527,3114870199710067516,3128363408077979435,3110661597762412331,12885593148806898655,16075932808407863986,5135953684943943843,7366282680656217348,3408713722882182243,5405855316183905358,6179253132197848164,16537883068642647,368814760729556275,18289706406994148791,1234374376982264637,2765954339216950352,5705803859647741427,16075233690597478191,16237557365943959057,17667656720414909857,17405073290201103165,69320149687071005,12615109931088892895,11186364381770224095,1383450549394928097,2475871632808353265,1924126799075467041,2440689443044319009,10033440624660671249,1305465502615736088,1811030959851704699,7656719560833565217,17735847463624848913,12961115804287669362,11046236919309475341,17591587163268719071,18293654826914903085,2440702658198083843,16950976025493495701,3463560930797962852,231179758086077941,16202402616342237666,17435005953143803216,16327587085073923573,3187974212968791538,17693004618869330133,4467323804298722365,16086309862244541020,13810287293782136257,2513247808092547057,17789944978338684702,2157807061822434365,10025816779649048418,2433033564778787355,3126094017200571359,7233047298692945423,2440794996132368454,2459869260100473767,12051059902768094707,2477246850671704466,1612751020330976336,4994318428006006259,10343710554332611919,10528845427739223128,16094213977870824738,4162416028464294177,3223658881250099744,3198791778235711103,5787174132650423263,17851331907812113452,14114038322028841533,2459857366530412075,18415746538740331308,8800842809213893863,16716732758306374623,3312875673666437602,4467504721883428621,8920442419167878925,3204491314957786812,3115913570445816546,16078153306709679890,15266957692480912323,12831496537966239507,1957592351274950440,17492597871922519538,2440705915173874493,77345849288564219,3900797102474633285,10683929636741895135,5859307796]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_6 : List (List Nat) := [[w1,w3,w111,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w92,w5],[w41,w1,w3,w2,w0,w4,w6],[w91,w1,w3,w2,w0,w4,w5],[w48,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w51,w0,w4,w5],[w34,w1,w3,w2,w0,w4,w5],[w7,w1,w3,w2,w0,w6],[w91,w1,w3,w2,w0,w4,w6],[w1,w79,w3,w2,w0,w4,w6],[w48,w1,w3,w2,w0,w4,w6],[w1,w3,w2,w51,w0,w4,w6],[w34,w1,w3,w2,w0,w4,w6],[w137,w1,w3,w2,w0,w4,w5],[w1,w3,w161,w2,w0,w4,w5],[w1,w3,w2,w0,w52,w4,w5],[w1,w3,w2,w70,w0,w4,w5],[w7,w137,w1,w3,w2,w0,w4],[w7,w1,w3,w161,w2,w0,w4],[w7,w1,w132,w3,w2,w0,w4],[w7,w1,w3,w2,w0,w52,w4],[w7,w1,w3,w2,w70,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_6 : LevelN true s27_T 7 s27_d_7_6 := levelStep_fast (nl := 706) (nx := s27_x_6) (decHints s27_P 865 [18240105588098338293,17696281336929702429,12475498020786492989,76902952254767648,16132489738220073221,15952986681612566049,17407502266088711135,2160287589668348445,1242217178110073314,7714968750136368593,17402328140132204017,2391936084326085149,7196714761516425695,11548639160528155639,7354773230948725215,17776911369847976754,2622869659927586016,1230950930062921634,7274945006135353397,13971778125555521103,5064103669826445913,15793548870285451126,1239096230804934567,8224259079647998483,9581976999520633074,17407313202367373993,15070134630528601988,9581737458878791165,1789018864900808153,17919756891636766830,1072411620585025465,2931761962143840431,17636036964487405342,17158466237284429101,15267064373674208801,3593594454909962745,16139488002522675120,14946082339104439251,17779017117549328059,4467024833207472096,7767933062145249190,2468849955375140088,15942171465343950715,1743723406918761976,8232008940559214641,2891918110102844207,7740502426641224671,13136829653071225823,4336387977232137719,4465815888984204255,11664274598450020758,9384937173991449847,2461417573657910428,16098973350272234140,9237691853459338467,877624837806613471,17851252832434987999,1157198746158594932,2458981893286018547,7740556301871539167,4336395673819145183,15938845703779186616,16106271186222309169,4463562969056148929,17509219084797992354,2480988605285683076,11548638025606966738,3900793791732593119,4980779653161752164,17707982640857944385,13788356374355579227,361186486530955173,10828422960209039859,16420006615275283423,5740305657250438937,1378718935138930969,11887901122560626995,18047263871161361508,8224262389151267492,1663924787217504051,5904519875571815105,6565080553410730769,15122906486276436447,14861302844731833840,2159684720415363571,5907495515774590803,16420003231143407889,1250863524559321277,6583125482555963679,18438827092545037279,18204639555190195005,1221565188509118865,10024799433892856561,16094477016899334623,1958852471274191153,3423566020671173599,1221565218922577400,1086761549557915409,16108073212001096950,12768795024246223922,10101002166059613681,17572939359541518107,5718327934973875450,6989203851525140761,3702229438556747279,13911987851384274417,16107982914625447154,16076671159784487923,17704270120100950067,17572818219743271844,4463967465184817869,777082860678394]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := ((s27_d_7_0 ++ (s27_d_7_1 ++ s27_d_7_2)) ++ ((s27_d_7_3 ++ s27_d_7_4) ++ (s27_d_7_5 ++ s27_d_7_6)))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append (LevelN_append s27_l_7_0 (LevelN_append s27_l_7_1 s27_l_7_2)) (LevelN_append (LevelN_append s27_l_7_3 s27_l_7_4) (LevelN_append s27_l_7_5 s27_l_7_6)))
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 324 = s27_d_7.length := by decide +kernel
def s27_d_8_0 : List (List Nat) := [[w37,w1,w3,w2,w0,w4,w5],[w18,w1,w3,w2,w0,w4,w5],[w15,w1,w3,w2,w0,w4,w5],[w14,w1,w3,w2,w0,w4,w5],[w30,w1,w3,w2,w0,w4,w5],[w55,w1,w3,w2,w0,w4,w5],[w56,w1,w3,w2,w0,w4,w5],[w1,w29,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w27,w4,w5],[w49,w1,w3,w2,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_0 : LevelN true s27_T 8 s27_d_8_0 := levelStep_fast (nl := 324) (nx := s27_x_7) (decHints s27_P 809 [16191846661058848262,31243788433230497,562962838359811,9082325500879183457,18071237494365359183,2953604028178788115,10590991051013145711,12752803967388380751,17757556942610346228,6860238925151401016,1364946083120442352,7714506046940377666,5787229303525969710,17318995924047908944,17562326674366072168,14337842152404574134,11237534882776463551,13545348854970280079,15302490068044710900,5300670736063964629,10314421200712420671,9109444139796522522,10119713569251991133,16125413547923865407,6799716244368389489,14949824167674379255,14347897553932581056,18334680768074182543,16137791749194161945,16126163459478712961,7683401222887093633,5502541456085038182,7020252287266058563,7728008508433862430,5500576936623000494,11496834013301895807,5512066855357619446,14513164229545654777,9194413051428711668,14492015779878560611,18234973794435274228,16128503714675750096,18059255238000246417,17456719551560817181,7954270004996628937,14770627320128597263,2159654000980894175,2175780747384561562,9171579125523148047,2157507214286480885,11606270958242959627,3106904373727195409,17935076516125602097,2157765316088358593,17848293007073337163,2170189229336199136,12330290695693003807,14636122515491762655,153963453636239633,2157825251228119714,2157843225584476907,1722294774459933196,2157718860526121702,17662919955097706284,1306415487170599965,18419531097069448479,12615182963199778709,16071871383847960576,11213118688830294977,12810289001954741917,17993201985193123321,16113035737059499037,17307575263397022913,1152956689784298525,17573305359372688640,15697029448553528349,16100869061459484025,12622166729001235153,6127096575599440323,8646119197756352208,13173872576228348383,17704177707430957812,22606865082998738,12672096563452887519,15481571035719206148,5404328240931591590,14780238630678821195,16094445825167269369,1288556387367780305,16275810132491886373,2158879945551388147,16176399829807661166,3489445973484236961,9007405422484976,10408345673122570256,18329594401325377017,9083302210258755564,7958416444002010799,17995854119224343036,14907441960943472157,44560162303]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_1 : List (List Nat) := [[w10,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w11,w5],[w8,w1,w3,w2,w0,w4,w5],[w1,w32,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w5,w81],[w67,w1,w3,w2,w0,w4,w5],[w33,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w12,w5],[w35,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w46,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_1 : LevelN true s27_T 8 s27_d_8_1 := levelStep_fast (nl := 324) (nx := s27_x_7) (decHints s27_P 891 [16077602138590249973,6759281090037240561,17578076239330729180,17685387203869363997,2157597200528378775,17463817920859725727,1076887105623281437,6898234719409822645,2160522352125479797,992212163879746427,5794707773477357020,1165852104995047855,15888081315555046661,8120191545706067806,6930460061821008559,207025042682741471,17576652723780865801,16077346265128845299,4545809215996688898,6049954839372660581,431252582507269456,15349678078974728949,14818475938804543980,6702165211978261310,207130595946354095,4372822550743333631,14047379528107680515,1359806026519282002,17640610749274467830,18122236456576516397,4444966168127643949,10876720934402654256,3421876101745730768,13969923024952958514,12936717665313526,16365602887208993587,17524580570312598737,16069456993967923501,16423205222747418914,2163421218815213569,17532411042764621455,9952378273041436505,18560451526660943,3310146079075336352,13511289279098978,16145455198175883265,3670962966233210899,17371280492581102303,77038579060154925,18162450564416401493,18162446788023154895,17443041673209291231,5787213903585002029,2246750860590731344,2245644928537466346,2457030234526945786,1167240642894683937,2531624566030012962,3665655245582775007,2814797532503555,217636090356708063,17428965755181216479,17771195288176770737,2447703786001018871,2456127690446462994,3423630681465389809,1306634548172431896,3665672905734894303,1270316090280452379,1238784502516624881,230213490537542367,4521878625750970142,5736500680703930495,869001343192259826,3311558654895873039,13902893597689139232,4818574721819992414,4544433577416071617,4823653456251142897,4826064119514849551,10850370928662933987,17595470414333801935,17983347330735419385,3311220146309378093,16097041479455707220,8299566075938207554,2175537245085254367,3738286384502907151,16111982668214812446,4818656101877914178,16080416117562289659,7452947020774977090,17389206333126820575,12034553749544838445,16402689427096269327,17470101968150273009,3397400972391175469,9092501707550564606,18136522495270452783,16100898700686614498,2512760341589261265,17803905770931092217,3683417768510754592,16102148637373701107,17838743776395147090,17505748006299308018,17507569301055430929,17509608267021512783,10749512872713318881,8926662008489054465,16213238015550222351,1121667962312389026,16074211552813191033,10677461944271706706,3311519794300256503,70085]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_2 : List (List Nat) := [[w1,w3,w2,w0,w4,w5,w43],[w47,w1,w3,w2,w0,w4,w5],[w41,w1,w3,w2,w0,w4,w5],[w1,w3,w2,w0,w4,w5,w6],[w1,w3,w2,w0,w4,w6],[w7,w1,w3,w2,w0,w4,w5],[w7,w1,w3,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_2 : LevelN true s27_T 8 s27_d_8_2 := levelStep_fast (nl := 324) (nx := s27_x_7) (decHints s27_P 581 [18018747053264534863,10984806650894487410,8283385746372391673,7071323032663495201,18063825049461320207,1589754373105442656,5971526957595763423,7124465168500662830,2387491548953157872,3312785628020220458,2585385161837189477,17452049104529912098,3904042956396570157,17483539049635246594,3310747301007467056,17447564110972772182,4481351352222830376,17676395950217581815,17806723788886593367,17739446372112784669,1094646366689034797,4818694517452640115,1258243659578551418,1591478314757722658,1157735591162420575,17379708832838848282,5712518233506035245,10434627310338411508,1463500503905027321,16111976340716261150,2148536841811121410,4681936080196525854,16255552500396056878,17370902668124761586,16696734664012819286,2177132869910591152,3310826400634314225,17487229393379156694,17429880733399203357,17374371841213407789,16586179093649826861,8868118159478169211,3310460425663029922,3414536853998658245,1670256354946899758,7775173052126671155,17779806068872539003,7719775789551676297,16275813468889620091,3311248475671244286,2175774857204015671,2474497037190242939,6994397182404489951,9740706557669011809,1232316232911356177,3547273958897840863,4493338555241279262,16396367222378623455,2187360782718275857,18438263944754155999,1239298111887867949,1233478210534650591,4270220807128159665,9668649052596670771,12768603737964012305,8277356351650455320,16077414022226467613,17923850640780377970,4033184088257694600,16104060767324726155,6565747991257675489,901342607696670]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8 : List (List Nat) := (s27_d_8_0 ++ (s27_d_8_1 ++ s27_d_8_2))
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := (LevelN_append s27_l_8_0 (LevelN_append s27_l_8_1 s27_l_8_2))
def s27_x_8 := toC16 s27_d_8
theorem s27_n_8 : 27 = s27_d_8.length := rfl
def s27_d_9 : List (List Nat) := [[w1,w3,w2,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9 : LevelN true s27_T 9 s27_d_9 := levelStep_fast (nl := 27) (nx := s27_x_8) (decHints s27_P 48 [17728125171406957391,1438362380113688072,2953604028039110310,5733911628889409267,17526028907485758462,17779983040457773044,33270461205]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 10 := lowSearch s27_B s27_l_9 (by decide +kernel)

def T_raw : Nat := 18232032551089077759
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s27_T) (V := 12) (p0 := 0) (p1 := 9) (p2 := 11) (p3 := 43) (by decide +kernel) (by decide +kernel) s27_B (by change LowN true s27_R s27_T 10; exact s27_L) h hlt

end PEqualNP.Outside.L_lib_24858

theorem PEqualNP.Outside.L_lib_24858 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18232032551089077759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_24858.lower 11 h
  omega

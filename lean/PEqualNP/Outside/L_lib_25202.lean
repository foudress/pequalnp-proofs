import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25202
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
def w0 : Nat := 18446462603027742720
def w1 : Nat := 18374966859414961920
def w2 : Nat := 17361641481138401520
def w3 : Nat := 14757395258967641292
def w4 : Nat := 12297829382473034410
def w5 : Nat := 18446744069414584320
def w6 : Nat := 18446650250148948650
def w7 : Nat := 18446744073456906480
def w8 : Nat := 225176545447116
def w9 : Nat := 18446742978492890880
def w10 : Nat := 1080880403494997760
def w11 : Nat := 1085102528146640640
def w12 : Nat := 18446687779573189836
def w13 : Nat := 18446727516610621680
def w14 : Nat := 280375465148160
def w15 : Nat := 187647121205930
def w16 : Nat := 18442521884633399280
def w17 : Nat := 4294967040
def w18 : Nat := 4294945450
def w19 : Nat := 18374966859163299840
def w20 : Nat := 1085102592318504960
def w21 : Nat := 71777214293606640
def w22 : Nat := 1085086035472220160
def w23 : Nat := 17361640450346250240
def w24 : Nat := 18422818335611355050
def w25 : Nat := 71776119077928960
def w26 : Nat := 18374967735588290508
def w27 : Nat := 57421771435671756
def w28 : Nat := 18379188984066604800
def w29 : Nat := 18374742559042843392
def w30 : Nat := 281470681805040
def w31 : Nat := 14699973487531969536
def w32 : Nat := 6124988953138320640
def w33 : Nat := 17361654726817545468
def w34 : Nat := 71776849222369450
def w35 : Nat := 252645120
def w36 : Nat := 4278255360
def w37 : Nat := 18446686903399861248
def w38 : Nat := 18446462602775101440
def w39 : Nat := 17294102948594384640
def w40 : Nat := 18446744073692839680
def w41 : Nat := 18374686483949813760
def w42 : Nat := 868082074056920076
def w43 : Nat := 18446650249896304800
def w44 : Nat := 18374873400926579200
def w45 : Nat := 18446742974197923840
def w46 : Nat := 1085097073538173450
def w47 : Nat := 9857404096456984780
def w48 : Nat := 18446479095702163200
def w49 : Nat := 18085043209519168250
def w50 : Nat := 18446742978240245760
def w51 : Nat := 17361641481391045370
def w52 : Nat := 12316969972951591662
def w53 : Nat := 18374950366740541440
def w54 : Nat := 14757395255545037004
def w55 : Nat := 17294099650059500544
def w56 : Nat := 67555076758044924
def w57 : Nat := 18446462603027808000
def w58 : Nat := 12321754755499010730
def w59 : Nat := 71777149870080240
def w60 : Nat := 14699974363705298124
def w61 : Nat := 16492674420480
def w62 : Nat := 17361657973812822000
def w63 : Nat := 18446744073709486080
def w64 : Nat := 18446650245854003200
def w65 : Nat := 12659524727630441130
def w66 : Nat := 57646071807790284
def w67 : Nat := 18422724877122972330
def w68 : Nat := 6148820867675914240
def w69 : Nat := 1083695196212432650
def w70 : Nat := 17365019232399323388
def w71 : Nat := 17361640450598895360
def w72 : Nat := 17361641481391046640
def w73 : Nat := 18446744009285042160
def w74 : Nat := 18446687775278235852
def w75 : Nat := 252643850
def w76 : Nat := 1085102527893995520
def w77 : Nat := 18446687779573137612
def w78 : Nat := 14757395255531667660
def w79 : Nat := 18446556061516125440
def w80 : Nat := 281406257299440
def w81 : Nat := 18446613012782483660
def w82 : Nat := 18446738554423931120
def w83 : Nat := 14757395258765525184
def w84 : Nat := 14757395255531684932
def w85 : Nat := 9838338564826909900
def w86 : Nat := 17216886076613765802
def w87 : Nat := 12297904441321516782
def w88 : Nat := 13889326430589865164
def w89 : Nat := 1085102592571146240
def w90 : Nat := 14757170082422194176
def w91 : Nat := 18378344610675883788
def w92 : Nat := 17294086455919964160
def w93 : Nat := 18014673391583296000
def w94 : Nat := 17365863648739717370
def w95 : Nat := 18389228770771053090
def w96 : Nat := 14699973779589745732
def w97 : Nat := 18446742978492887040
def w98 : Nat := 17510262536618963712
def w99 : Nat := 187939178982126
def w100 : Nat := 1080880455034605324
def w101 : Nat := 4279238400
def w102 : Nat := 18442505391958978800
def w103 : Nat := 9838263798036203724
def w104 : Nat := 18446463479201071308
def w105 : Nat := 1085102592570167040
def w106 : Nat := 17361641481390063600
def w107 : Nat := 18374966859414896640
def w108 : Nat := 71777214294589440
def w109 : Nat := 6148914326164296960
def w110 : Nat := 14757394382794312704
def w111 : Nat := 67555025218437360
def w112 : Nat := 18446687775278253124
def w113 : Nat := 6125139362893061580
def w114 : Nat := 17361553176863419050
def w115 : Nat := 225180823650252
def w116 : Nat := 18442516387075259120
def w117 : Nat := 4294905600
def w118 : Nat := 72056494543077120
def w119 : Nat := 14757395259826634700
def w120 : Nat := 70369817935872250
def w121 : Nat := 281105609588650
def w122 : Nat := 18446475848706886668
def w123 : Nat := 281470681808640
def w124 : Nat := 18446518896911462448
def w125 : Nat := 6148914691152302160
def w126 : Nat := 12297829383904668330
def w127 : Nat := 14757395255531719884
def w128 : Nat := 17365863605790044400
def w129 : Nat := 4294901760
def w130 : Nat := 9838263505978427528
def w131 : Nat := 17216961135462248174
def w132 : Nat := 723401728380766730
def w133 : Nat := 18429010879589711808
def w134 : Nat := 18422537230001766400
def w135 : Nat := 13889313184910721216
def w136 : Nat := 18446686903147216896
def w137 : Nat := 3689330050231904810
def w138 : Nat := 187647373847210
def w139 : Nat := 18446739679958006784
def w140 : Nat := 17578572591318409890
def w141 : Nat := 4294953984
def w142 : Nat := 3746751529407685290
def w143 : Nat := 18446500132451983906
def w144 : Nat := 225176545394892
def w145 : Nat := 1080880403495980810
def w146 : Nat := 14757395259826630382
def w147 : Nat := 1082287778378878720
def w148 : Nat := 1084258103216312064
def w149 : Nat := 18446556426588344400
def w150 : Nat := 16928726361196915438
def w151 : Nat := 18086362279875422890
def w152 : Nat := 864916305201908940
def w153 : Nat := 17216961135394876138
def w154 : Nat := 18446650250064734890
def w155 : Nat := 225176747560140
def w156 : Nat := 14757395255544250572
def w157 : Nat := 17361656943020670720
def w158 : Nat := 18446744009032397040
def w159 : Nat := 14757395258765525196
def w160 : Nat := 275951648832250
def w161 : Nat := 17721934948970067440
def w162 : Nat := 18442428082547632800
def w163 : Nat := 17365775344212091050
def w164 : Nat := 18226345803934399728
def w165 : Nat := 18446744069414636748
def w166 : Nat := 14757320200119158920
def w167 : Nat := 18374966859431673770
def w168 : Nat := 18374966855136728320
def w169 : Nat := 18398892232440938240
def w170 : Nat := 12250071364765024000
def w171 : Nat := 18432387754677305088
def w172 : Nat := 3675217672255110912
def w173 : Nat := 18442508690493862896
def w174 : Nat := 18442296759627559728
def w175 : Nat := 1081092385900908492
def w176 : Nat := 17361641481391042800
def w177 : Nat := 12658122850304700330
def w178 : Nat := 13892690936171643084
def w179 : Nat := 17365598692207165440
def w180 : Nat := 17365863670213570800
def w181 : Nat := 72057589758750960
def w182 : Nat := 18446463697991762160
def w183 : Nat := 18374967954379960560
def w184 : Nat := 18446463698244403440
def w185 : Nat := 1080880403495980800
def w186 : Nat := 17506321826814554866
def w187 : Nat := 12731870419501494448
def w188 : Nat := 17072280789786094828
def w189 : Nat := 3038287259199220266
def w190 : Nat := 12153149036796881064
def w191 : Nat := 3617008641903833650
def w192 : Nat := 5787213827046133840
def w193 : Nat := 2459565876494606882
def w194 : Nat := 11574427654092267680
def w195 : Nat := 3472328296227680304
def w196 : Nat := 18229723555195321596
def w197 : Nat := 47851476196393130
def w198 : Nat := 18432388630850633676
def w199 : Nat := 18446687779320546500
def w200 : Nat := 1152651755159227050
def w201 : Nat := 1152654100211371212
def w202 : Nat := 18446687779320545484
def w203 : Nat := 18446725307565779694
def w204 : Nat := 17294100526232829132
def w205 : Nat := 4294936780
def w206 : Nat := 10362651679770249420
def w207 : Nat := 15402554597436349900
def w208 : Nat := 18374911076379708484
def w209 : Nat := 72001441652264174
def w210 : Nat := 225176545412164
def w211 : Nat := 868152717476906052
def w212 : Nat := 93462783328000
def w213 : Nat := 18446742974197945600
def w214 : Nat := 275951648829680
def w215 : Nat := 225176545455854
def w216 : Nat := 3689330053465746090
def w217 : Nat := 18374962092001262250
def w218 : Nat := 11592453382729673454
def w219 : Nat := 12620117646766221858
def w220 : Nat := 71790189390793932
def w221 : Nat := 18446744069430313212
def w222 : Nat := 18379188992672268288
def w223 : Nat := 17365863670213570812
def w224 : Nat := 18446479095449518080
def w225 : Nat := 71793642544500720
def w226 : Nat := 13889326431646842828
def w227 : Nat := 9856278196549880012
def w228 : Nat := 14757395259823488972
def w229 : Nat := 12605200349170412270
def w230 : Nat := 14974412462840807628
def w231 : Nat := 262705969687274
def w232 : Nat := 868082898488525004
def w233 : Nat := 2947526570
def w234 : Nat := 14468034584795203788
def w235 : Nat := 16927600461289810670
def w236 : Nat := 18446744072648442060
def w237 : Nat := 14757395259018170316
def w238 : Nat := 18374966859415944960
def w239 : Nat := 18446725308997413614
def w240 : Nat := 18084822448200102450
def w241 : Nat := 18446737480934750720
def w242 : Nat := 18446463676769566970
def w243 : Nat := 70644695842880250
def w244 : Nat := 18085042135777344000
def w245 : Nat := 18084768331612160250
def w246 : Nat := 18014674465325120250
def w247 : Nat := 18422593451123684130
def w248 : Nat := 18446479138651836170
def w249 : Nat := 16535624093450
def w250 : Nat := 18422801799987261600
def w251 : Nat := 17339139675023015850
def w252 : Nat := 18422818335359037600
def w253 : Nat := 17361658016762494970
def w254 : Nat := 18446733014168761840
def w255 : Nat := 270411141019120
def w256 : Nat := 150409754740940
def w257 : Nat := 1085091533030360320
def w258 : Nat := 12321744061030441200
def w259 : Nat := 6849787018337015040
def w260 : Nat := 12321755120402473200
def w261 : Nat := 18229719139968940280
def w262 : Nat := 18432388338792857480
def w263 : Nat := 3675068138673698560
def w264 : Nat := 4222167601315850
def w265 : Nat := 1080874905936857600
def w266 : Nat := 18379189027016277770
def w267 : Nat := 17294091953478104320
def w268 : Nat := 1085097073285529600
def w269 : Nat := 14771750628812115182
def w270 : Nat := 18446650250132236800
def w271 : Nat := 18446650245870715050
def w272 : Nat := 18446462603027786410
def w273 : Nat := 18082233914359873520
def w274 : Nat := 12295108391841366000
def w275 : Nat := 6869413300897386240
def w276 : Nat := 12297923205865206000
def w277 : Nat := 280427004755724
def w278 : Nat := 18446729784353354496
def w279 : Nat := 4294904844
def w280 : Nat := 18378077429350272012
def w281 : Nat := 17578660955975578368
def w282 : Nat := 868349255382531852
def w283 : Nat := 936480493413534732
def w284 : Nat := 18446740710750158064
def w285 : Nat := 278107722415344
def w286 : Nat := 1085099229611756544
def w287 : Nat := 3746767223218188528
def w288 : Nat := 14920368394347727872
def w289 : Nat := 3746770586126266608
def w290 : Nat := 18446727568150229244
def w291 : Nat := 264965122486524
def w292 : Nat := 18446650542206724846
def w293 : Nat := 1085086087011827724
def w294 : Nat := 18389305796714557488
def w295 : Nat := 1139130107186577612
def w296 : Nat := 18389322302022021168
def w297 : Nat := 17577830755976937456
def w298 : Nat := 3688729501932519408
def w299 : Nat := 14973359357260730112
def w300 : Nat := 3689573991236825328
def w301 : Nat := 723406143607148046
def w302 : Nat := 12250052673067347456
def w303 : Nat := 47851768254169326
def w304 : Nat := 18442521936173006844
def w305 : Nat := 1080867209355461376
def w306 : Nat := 1085102592318508044
def w307 : Nat := 18374966855136758784
def w308 : Nat := 71777214277877964
def w309 : Nat := 18446518897147392768
def w310 : Nat := 18445242875265067690
def w311 : Nat := 3602876266761420
def w312 : Nat := 18442521884633333760
def w313 : Nat := 18442521880339480560
def w314 : Nat := 18446479091407257600
def w315 : Nat := 17365863670214492160
def w316 : Nat := 1080880407538241280
def w317 : Nat := 4294966010
def w318 : Nat := 17216956720235866858
def w319 : Nat := 18422812838053214890
def w320 : Nat := 57434965575208140
def w321 : Nat := 4294967280
def w322 : Nat := 18446727516593909760
def w323 : Nat := 16557098929920
def w324 : Nat := 18446727516610625520
def w325 : Nat := 18446727512332370160
def w326 : Nat := 6126396328022201600
def w327 : Nat := 14703351187253283840
def w328 : Nat := 18379188979787366400
def w329 : Nat := 18062530365337829290
def w330 : Nat := 922112900092133580
def w331 : Nat := 18446744073441181440
def w332 : Nat := 17361658038221602560
def w333 : Nat := 1085086039498817280
def w334 : Nat := 18398892597512830800
def w335 : Nat := 12249977906360528640
def w336 : Nat := 18432388630849847232
def w337 : Nat := 3674993372084322048
def w338 : Nat := 18446687779573186752
def w339 : Nat := 1095216660720
def w340 : Nat := 280375465144320
def w341 : Nat := 18446742978491907840
def w342 : Nat := 280375716806400
def w343 : Nat := 18374967954631622640
def w344 : Nat := 18374686483949817600
def w345 : Nat := 12659530225188581290
def w346 : Nat := 361700842715546880
def w347 : Nat := 868082022517312512
def w348 : Nat := 13889313236450328780
def w349 : Nat := 18446744069667229440
def w350 : Nat := 17216886368671541998
def w351 : Nat := 18446479160126672640
def w352 : Nat := 17361658038237331440
def w353 : Nat := 264913582882800
def w354 : Nat := 1085086035472224000
def w355 : Nat := 18442521884633395440
def w356 : Nat := 17365863670214553840
def w357 : Nat := 18442521884381741040
def w358 : Nat := 17723336826295808240
def w359 : Nat := 18229710309516177648
def w360 : Nat := 6147507294877799760
def w361 : Nat := 14754017507706719424
def w362 : Nat := 18442240478376099840
def w363 : Nat := 4293984240
def w364 : Nat := 18446744069666246400
def w365 : Nat := 18446738554676574970
def w366 : Nat := 6148909172203540560
def w367 : Nat := 14757382013288497344
def w368 : Nat := 13245679143948
def w369 : Nat := 18446744073709547760
def w370 : Nat := 4294963440
def w371 : Nat := 12297922840961417130
def w372 : Nat := 14757170958595522764
def w373 : Nat := 18446744069414649600
def w374 : Nat := 18374966859431673600
def w375 : Nat := 18374966855136771840

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w130,w131,w2],[w4,w3,w186],[w4,w187,w3],[w4,w188,w2],[w189,w3,w2],[w190,w3,w2],[w191,w4,w2],[w132,w192,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w130,w4,w3,w2],[w4,w3,w131,w2],[w193,w4,w3,w2],[w194,w4,w3,w2],[w4,w3,w2,w49],[w132,w4,w3,w2],[w195,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 781386458359925464
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16,64,128,512,2048]
def s1_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [45024]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 12609145457021333244
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s4_QM : List Nat := [1,2,256,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1]]
def s4_d_3 : List (List Nat) := [[w32,w3,w2,w1],[w4,w2,w196,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 4 [12816]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 12605290569253453052
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,22,30),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,4,11,13,14,21,22,25,26,31],[0,9,20,24,30])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,16,2048,8192,16384,2097152,4194304,33554432,67108864,2147483648]
def s5_QM : List Nat := [1,512,1048576,16777216,1073741824]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 10 5 32 36319351833633 1125899906842623 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w4,w3,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [2016]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 9838320062107794424
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (281470681808895,5,[0,2,3,1],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(281470681808895,5,[0,2,3,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,5,6,9,12,15,23],[1,2,14,21,22,25])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,512,4096,32768,8388608]
def s6_QM : List Nat := [2,4,16384,2097152,4194304,33554432]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 7 6 64 69810262081 4398046511103 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w4,w3,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1504]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 202102117111825102
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,64,128,512]
def s7_QM : List Nat := [1,16,32,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12948046500200494
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3093457196460944110
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s9_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12154274953883855020
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s10_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 1080317444951510782
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s11_QM : List Nat := [1,256,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 211109453807616750
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,64,128,512]
def s12_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 13228971721162670
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(217020518514230019,3,[0,3,4],false),(6148914691236517205,4,[1,3,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(71777214294589695,4,[0,1,4,2],false),(71776119077928960,3,[0,1,2],false),(4919131752989213764,3,[4,2,3],true),(14757395258967641292,4,[4,2,3,0],true),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,3,1,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,7,8,9,10,14,17,18,19,21],[0,6,16,22,23,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,128,256,512,1024,16384,131072,262144,524288,2097152]
def s13_QM : List Nat := [1,64,65536,4194304,8388608,33554432,67108864,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 9 9 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,6,7,8,1,0,5,9,2,10,11,4,12,13,14,15],[16,17,18]]
def s13_d_3 : List (List Nat) := [[w3,w24,w133,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w4,w3,w2,w1,w134],[w135,w3,w1,w24,w0],[w42,w3,w1,w24,w0],[w3,w2,w1,w134,w24],[w4,w3,w1,w133,w0],[w4,w3,w1,w91,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 4 [21879]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 6 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w4,w3,w2,w1,w24,w0],[w3,w2,w1,w24,w0],[w197,w3,w2,w1,w0],[w68,w4,w3,w2,w1,w0],[w4,w135,w3,w1,w0],[w42,w4,w3,w1,w0],[w4,w2,w1,w198,w0],[w27,w4,w2,w1,w0],[w4,w3,w1,w16,w0],[w111,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 6) (nx := s13_x_4) (decHints s13_P 69 [12803927547222595700,3103658959048171584,5866525875874510098,78057702023094293,135163317447701854]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 10 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w4,w3,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 10) (nx := s13_x_5) (decHints s13_P 48 [9514497925946041364,6102660323803341236,2556679764266013019,185074467]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 9852742356132690168
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,5,[0,2,4,1],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,5,[0,2,4,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,5,6,12,17,20,23,27],[1,2,8,22,25,26,28])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,32,64,4096,131072,1048576,8388608,134217728]
def s14_QM : List Nat := [2,4,256,4194304,33554432,67108864,268435456]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 127 8 7 128 567382630219905 72057594037927935 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w4,w3,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1504]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 776882790012029640
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,1,3]]
def s15_d_3 : List (List Nat) := [[w27,w4,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 4 [12816]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 47512680586071176
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,2,10),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[3,7,10,19,21],[1,2,5,8,17,20,26,29])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,128,1024,524288,2097152]
def s16_QM : List Nat := [2,4,32,256,131072,1048576,67108864,536870912]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 5 8 256 4311810305 1099511627775 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w4,w3,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2016]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 9851867969510497720
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,6,[3,4,1,0],true) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,6,[3,4,1,0],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[3,5,10,12,15,20,23],[1,2,13,16,22,26,28])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,1024,4096,32768,1048576,8388608]
def s17_QM : List Nat := [2,4,8192,65536,4194304,67108864,268435456]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 7 7 128 4432676798593 562949953421311 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 : List (List Nat) := [[w4,w3,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [126944]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 12606893622847385332
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (14757395258967641292,5,[2,3,0],true) := mkSlice (w := 2) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(14757395258967641292,5,[2,3,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[2,4,5,6,7,9,10,11,13,15],[0,1,3,8,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,16,32,64,128,512,1024,2048,8192,32768]
def s18_QM : List Nat := [1,2,8,256,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [45024]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 12321566953758982108
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[2,4,7,8,10,13,18,20,21,25,27],[0,5,16,24,26])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,16,128,256,1024,8192,262144,1048576,2097152,33554432,134217728]
def s19_QM : List Nat := [1,32,65536,16777216,67108864]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_6 : List (List Nat) := [[w4,w3,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [126944]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 110339874523447688
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,128,256]
def s20_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 8191 3 13 8192 67117057 549755813887 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [53216]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 48076730051251592
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,6,[0,4,2,3],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,6,[0,4,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[3,8,10,14,17,21],[1,2,6,9,12,20,25,26,30])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,256,1024,16384,131072,2097152]
def s21_QM : List Nat := [2,4,64,512,4096,1048576,33554432,67108864,1073741824]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 511 6 9 512 35253226045953 18014398509481983 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 : List (List Nat) := [[w4,w3,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [135136]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 264027556895392682
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,32,128,256,512]
def s22_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 4484830621331182
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,2,15,16],[0,4,8,20,24,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,32768,65536]
def s23_QM : List Nat := [1,16,256,1048576,16777216,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 4 6 64 266305 16777215 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w4,w3,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 12299048002134146814
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,2,4,10,12,14,18,31],[0,8,20,22,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [2,4,16,1024,4096,16384,262144,2147483648]
def s24_QM : List Nat := [1,256,1048576,4194304,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 31 8 5 32 35468117025 1099511627775 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_4 : List (List Nat) := [[w4,w3,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 17294089677398080238
def s25_R : List Nat := [0,1,2,3,4,5]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,0,16),(5,11,43)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1145324612,5,[2,4,3],true) := mkSlice (w := 2) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (4919131752989213764,6,[4,5,3,2],true) := mkSlice (w := 2) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (281470681808895,6,[2,0,1,5,3],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (18446744069414584320,6,[2,3,0,1,4],false) := mkSlice (w := 32) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (1085102592571150095,7,[0,1,3,4,5],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (3689348814741910323,6,[3,2,0,5,4],false) := mkSlice (w := 0) s25_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (12297829382473034410,6,[5,4,1,2,3],true) := mkSlice (w := 1) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (6148914691236517205,7,[2,3,1,4,5],false) := mkSlice (w := 0) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (4294967295,7,[3,0,1,4,2],false) := mkSlice (w := 0) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (1431655765,6,[3,1,4,2],false) := mkSlice (w := 0) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (14757395258967641292,7,[4,5,0,3,2],true) := mkSlice (w := 2) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (71777214294589695,5,[0,1,2,5,4],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (3435973836,6,[2,4,0,3],true) := mkSlice (w := 2) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_13 : SliceProp true s25_R s25_T (18374966859414961920,5,[2,0,4,1,5],false) := mkSlice (w := 8) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(1145324612,5,[2,4,3],true),(4919131752989213764,6,[4,5,3,2],true),(281470681808895,6,[2,0,1,5,3],false),(18446744069414584320,6,[2,3,0,1,4],false),(1085102592571150095,7,[0,1,3,4,5],false),(3689348814741910323,6,[3,2,0,5,4],false),(12297829382473034410,6,[5,4,1,2,3],true),(6148914691236517205,7,[2,3,1,4,5],false),(4294967295,7,[3,0,1,4,2],false),(1431655765,6,[3,1,4,2],false),(14757395258967641292,7,[4,5,0,3,2],true),(71777214294589695,5,[0,1,2,5,4],false),(3435973836,6,[2,4,0,3],true),(18374966859414961920,5,[2,0,4,1,5],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_13
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(1,1,2)]),(0,[(1,1,2),(0,3,0)]),(1,[]),(2,[(2,1,3),(3,5,2)]),(0,[]),(0,[(3,0,1)]),(3,[(1,2,4)]),(2,[(3,3,4),(3,5,2)]),(4,[(2,1,3),(2,5,2)]),(4,[(1,2,3),(2,5,4)]),(4,[(1,2,3),(0,5,4)]),(5,[(2,2,4)]),(0,[(3,1,2)]),(4,[(2,1,3)]),(6,[(3,1,2)]),(7,[(0,0,1),(1,5,3)]),(6,[]),(1,[(0,2,3),(1,4,0)]),(4,[]),(8,[]),(3,[]),(7,[]),(4,[(2,0,2)]),(6,[(1,0,3)]),(9,[(2,0,3)]),(0,[(3,0,2)]),(10,[]),(5,[]),(2,[]),(9,[]),(6,[(1,1,2)]),(1,[(3,0,2)]),(11,[]),(5,[(1,1,3)]),(4,[(3,0,2),(3,5,1)]),(11,[(1,2,3)]),(1,[(1,0,2)]),(9,[(1,0,2),(2,4,3)]),(12,[]),(1,[(2,0,2)]),(0,[(2,1,2)]),(10,[(2,0,4),(1,5,3)]),(10,[(1,0,3),(2,5,4)]),(12,[(1,1,3)]),(10,[(2,0,3)]),(3,[(2,3,4)]),(1,[(2,0,3)]),(10,[(0,0,3)]),(3,[(3,0,1)]),(6,[(2,0,3)]),(9,[(0,2,3)]),(4,[(1,0,3),(0,5,4)]),(0,[(0,0,1)]),(7,[(1,1,3),(2,5,0)]),(8,[(1,0,3),(2,5,4)]),(9,[(2,0,2)]),(9,[(1,0,2)]),(4,[(1,0,3),(2,5,4)]),(9,[(0,0,2),(1,4,3)]),(9,[(1,2,3)]),(2,[(2,1,3),(1,5,0)]),(4,[(1,0,3)]),(5,[(1,2,4)]),(2,[(1,0,3)]),(4,[(0,1,2),(1,0,3)]),(2,[(2,1,3)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(4,[(2,1,2),(1,0,3)]),(4,[(1,0,3),(1,1,3)]),(4,[(1,0,3),(2,1,3)]),(2,[(3,0,4)]),(4,[(2,0,3)]),(7,[(3,1,3)]),(7,[(1,1,3)]),(9,[(2,2,3)]),(0,[(2,0,1)]),(9,[(3,2,3)]),(4,[(1,0,3),(1,2,3)]),(4,[(2,2,3),(1,0,3)]),(4,[(0,3,4),(1,0,3)]),(2,[(3,0,3)]),(4,[(3,3,4),(1,0,3)]),(2,[(3,3,4)]),(6,[(0,2,4)]),(1,[(1,0,3)]),(4,[(2,0,3),(2,1,3)]),(3,[(2,2,4),(2,3,4)]),(3,[(2,2,4)]),(4,[(2,0,3),(1,2,3)]),(4,[(2,0,3),(2,2,3)]),(9,[(1,0,2),(0,4,3)]),(4,[(3,0,3),(3,5,1)]),(4,[(3,0,3),(1,5,2)]),(12,[(3,0,3)]),(5,[(3,3,4)]),(12,[(2,0,1)]),(13,[]),(4,[(0,1,2),(1,5,3)]),(4,[(0,1,2)]),(4,[(2,1,2),(1,5,0)]),(4,[(2,1,2)]),(4,[(2,1,2),(1,5,3)]),(4,[(1,1,2)]),(7,[(3,0,3),(3,5,1)]),(7,[(0,1,3)]),(4,[(0,1,3),(1,5,0)]),(4,[(0,1,3),(1,5,2)]),(3,[(1,3,4)]),(4,[(1,1,3)]),(4,[(1,1,3),(1,2,3)]),(4,[(2,2,3),(1,1,3)]),(12,[(1,1,3),(0,4,0)]),(12,[(1,1,3),(2,4,0)]),(5,[(0,0,1)]),(10,[(2,0,4),(3,5,3)]),(1,[(2,0,3),(3,4,2)]),(4,[(2,1,3),(0,5,2)]),(12,[(3,0,1),(3,4,3)]),(5,[(3,0,1)]),(1,[(2,0,3),(1,4,2)]),(12,[(3,0,1),(1,4,3)]),(10,[(1,0,3)]),(4,[(2,1,3),(1,2,3)]),(4,[(2,1,3),(2,2,3)]),(12,[(2,1,3)]),(4,[(1,2,3)]),(1,[(2,2,3)]),(4,[(3,2,3)]),(8,[(2,0,4)]),(4,[(1,2,4)]),(3,[(0,0,1)]),(2,[(0,3,4)]),(9,[(2,2,3),(1,4,0)]),(8,[(2,3,4),(1,5,0)]),(4,[(2,2,3),(1,2,3)]),(9,[(0,0,2)]),(12,[(0,1,3)]),(8,[(0,0,3),(3,5,4)]),(8,[(1,0,3),(0,5,4)]),(9,[(3,0,2)]),(9,[(0,0,3),(1,4,2)]),(12,[(0,0,3),(1,4,1)]),(4,[(0,1,4),(1,5,0)]),(4,[(2,2,3)]),(4,[(3,2,3),(1,5,0)]),(4,[(3,2,3),(3,5,1)]),(4,[(0,3,4),(1,5,0)]),(4,[(0,3,4),(3,5,1)]),(4,[(0,3,4),(1,5,2)]),(10,[(1,0,3),(0,5,4)]),(4,[(2,2,4),(3,5,1)]),(12,[(3,1,3)]),(8,[(0,0,3),(1,5,4)]),(4,[(2,3,4),(1,5,2)]),(7,[(0,0,1)]),(1,[(0,2,3)]),(4,[(0,0,2)]),(7,[(2,0,1)]),(1,[(3,2,3)]),(7,[(2,0,3)]),(1,[(3,0,3)]),(7,[(3,0,1)]),(4,[(1,0,2)]),(7,[(2,1,3)]),(7,[(1,0,1)]),(1,[(1,2,3)]),(4,[(3,0,2)]),(10,[(1,3,4)]),(10,[(1,0,4)]),(10,[(2,0,4)]),(9,[(1,0,3)]),(7,[(1,0,3)]),(7,[(3,0,3)]),(8,[(2,0,3)]),(2,[(0,1,3)]),(4,[(3,0,3)]),(4,[(3,0,3),(3,5,2)]),(10,[(2,3,4)]),(4,[(3,1,2)]),(10,[(3,0,3)]),(4,[(0,1,3)]),(4,[(0,1,3),(3,5,2)]),(12,[(1,0,3)]),(12,[(1,0,1)]),(5,[(3,1,3)]),(4,[(0,2,3)]),(8,[(3,0,4)]),(8,[(0,0,4)]),(2,[(0,0,4)]),(4,[(3,3,4)]),(12,[(3,0,1)]),(7,[(3,0,3),(1,5,1)]),(8,[(2,3,4),(3,5,0)]),(9,[(2,2,3),(3,4,0)]),(9,[(0,0,3)]),(12,[(0,0,3)]),(4,[(0,2,4)]),(9,[(3,0,3)]),(12,[(2,0,3)]),(4,[(3,2,4)]),(4,[(3,0,4)]),(4,[(0,1,4)]),(4,[(0,3,4)]),(4,[(0,2,3),(1,5,0)]),(4,[(0,2,3),(3,5,1)]),(7,[(1,1,3),(0,5,0)]),(1,[(1,0,2),(2,4,3)]),(4,[(2,2,4)]),(4,[(1,3,4)]),(4,[(2,3,4),(1,5,0)]),(4,[(2,3,4),(3,5,1)]),(4,[(2,3,4)]),(4,[(2,3,4),(3,5,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,5,6,7,9,11,12,14,16,17,18,19,24,25,26,28,29,30,31,33,34,35,37,38,41,44,47,61,62],[0,4,8,10,20,21,22,23,36,40,42,43,48,49,50,51,53,54,56,57,58])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,32,64,128,512,2048,4096,16384,65536,131072,262144,524288,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648,8589934592,17179869184,34359738368,137438953472,274877906944,2199023255552,17592186044416,140737488355328,2305843009213693952,4611686018427387904]
def s25_QM : List Nat := [1,16,256,1024,1048576,2097152,4194304,8388608,68719476736,1099511627776,4398046511104,8796093022208,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,72057594037927936,144115188075855872,288230376151711744]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 215 215 2097151 30 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,2251800887427584,18014407099420672,144115256795365376,549756076032,4398048608257,35184388866056,281475110928448,512]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[29,3,30,39,5,28,17,19,27,22,20,21,98,33,62,14],[64,127,7,24,72,63,145,46,15,57,34,73,110,82,44,36],[49,10,25,129,11,55,102,37,95,130,137,58,141,123,187,60],[100,163,169,181,40,165,166,75,1,43,179,170,175,76,173,45],[68,84,126,172,47,54,138,398,86,106,109,153,12,32,42,74],[164,48,52,56,66,171,174,224,89,128,215,216,219,220,227,329],[115,116,414,135,167,168,218,222,223,225,226,228,229,38,235,237],[248,258,271,280,283,326,87,336,348,105,360,361,372,411,446,461],[464,217,221,9,31,233,50,240,241,242,244,249,255,256,257,260],[268,272,278,291,296,302,317,323,328,333,337,346,347,351,352,357],[359,362,364,114,368,118,378,381,387,390,394,406,407,408,428,436],[437,445,460,465,177,182,0,230,231,232,234,51,236,238,239,243],[245,247,250,251,262,265,270,71,273,277,279,281,282,284,285,287],[288,289,78,290,295,298,301,303,304,305,306,308,310,312,315,325],[327,330,331,334,335,338,340,342,343,344,345,350,353,354,358,365],[366,373,374,377,379,380,386,388,389,391,393,395,397,399,131,409],[410,412,413,423,429,140,431,435,447,463,157]]
def s25_d_4 : List (List Nat) := [[w3,w92,w6,w37,w7],[w3,w2,w1,w6,w136],[w2,w1,w0,w6,w199],[w92,w6,w12,w9,w7],[w2,w1,w6,w12,w50],[w200,w2,w12,w9,w5],[w201,w2,w6,w9,w5],[w2,w1,w6,w112,w9],[w2,w1,w6,w74,w9],[w10,w3,w19,w38,w6],[w137,w3,w2,w1,w38],[w138,w3,w2,w1,w43],[w4,w23,w1,w0,w74],[w11,w4,w1,w0,w74],[w11,w4,w1,w0,w202],[w2,w1,w0,w74,w203],[w4,w204,w2,w139,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 17 = s25_d_4.length := rfl
def s25_d_5_0 : List (List Nat) := [[w11,w4,w3,w93,w0,w5],[w8,w69,w4,w1,w0,w7],[w69,w4,w3,w19,w0,w7],[w21,w69,w4,w3,w0,w7],[w4,w2,w1,w0,w81,w7],[w4,w2,w1,w81,w9,w5],[w25,w4,w2,w1,w81,w5],[w205,w4,w2,w1,w0,w81],[w206,w4,w2,w1,w0,w5],[w47,w4,w2,w28,w0,w5],[w47,w4,w2,w19,w0,w7],[w21,w47,w4,w2,w0,w7],[w11,w47,w4,w1,w0,w5],[w17,w47,w4,w2,w1,w0],[w113,w4,w2,w1,w0,w7],[w4,w207,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w43],[w8,w4,w2,w51,w1,w0],[w4,w3,w51,w1,w16,w0],[w10,w4,w3,w1,w0,w43],[w4,w3,w94,w1,w0,w7],[w18,w11,w4,w3,w1,w0],[w18,w3,w2,w140,w1,w0],[w3,w92,w2,w6,w37,w5],[w111,w3,w2,w6,w37,w5],[w3,w2,w1,w6,w37,w7],[w18,w3,w2,w1,w6,w37],[w141,w3,w2,w1,w6,w37],[w18,w142,w3,w2,w1,w0],[w3,w70,w1,w0,w6,w7],[w18,w3,w2,w1,w95,w0],[w3,w2,w1,w95,w0,w7],[w2,w1,w48,w6,w12,w5],[w10,w1,w0,w6,w12,w7],[w75,w2,w1,w0,w6,w12],[w2,w1,w6,w12,w9,w7],[w30,w2,w1,w6,w12,w7],[w2,w1,w0,w43,w6,w12],[w92,w2,w6,w12,w9,w5],[w111,w2,w6,w12,w9,w5],[w23,w1,w6,w12,w9,w5],[w11,w1,w6,w12,w9,w5],[w2,w44,w6,w12,w9,w5],[w34,w2,w6,w12,w9,w5],[w18,w2,w1,w6,w12,w9],[w17,w2,w1,w6,w12,w9],[w2,w208,w1,w0,w6,w5],[w2,w51,w1,w0,w6,w12],[w18,w2,w1,w0,w6,w112],[w2,w1,w0,w6,w112],[w3,w55,w2,w0,w6,w5],[w56,w3,w2,w0,w6,w5],[w8,w55,w2,w0,w6,w5],[w8,w56,w2,w0,w6,w5],[w18,w8,w2,w1,w0,w143],[w8,w10,w1,w0,w6,w7],[w75,w8,w2,w1,w0,w6],[w8,w30,w2,w1,w6,w5],[w8,w30,w2,w1,w6,w7],[w8,w2,w1,w0,w43,w6],[w8,w114,w2,w1,w0,w6],[w209,w2,w1,w0,w6,w5],[w115,w2,w1,w0,w6,w5],[w8,w2,w1,w57,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 17) (nx := s25_x_4) (decHints s25_P 21 [5754759193625230207,12895863069492622070,18171775112434548959,1231512949506061]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := [[w8,w2,w1,w0,w6,w82],[w18,w210,w2,w1,w0,w6],[w8,w2,w51,w1,w0,w6],[w3,w51,w1,w16,w0,w6],[w75,w10,w3,w1,w0,w6],[w10,w3,w19,w0,w6,w7],[w21,w10,w3,w0,w6,w7],[w10,w3,w1,w38,w6,w7],[w30,w10,w3,w1,w6,w7],[w10,w3,w1,w0,w43,w6],[w10,w3,w1,w0,w6,w82],[w137,w3,w2,w1,w0,w7],[w83,w3,w2,w1,w38,w6],[w11,w3,w1,w0,w6,w7],[w3,w2,w1,w0,w6,w50],[w96,w2,w1,w0,w6,w7],[w3,w94,w1,w0,w6,w7],[w3,w2,w19,w1,w38,w6],[w138,w3,w2,w1,w6,w7],[w3,w2,w1,w38,w43,w6],[w30,w3,w2,w1,w43,w6],[w211,w114,w2,w1,w0,w6],[w3,w71,w2,w1,w0,w6],[w11,w20,w3,w1,w0,w6],[w20,w3,w1,w116,w0,w6],[w20,w96,w2,w1,w0,w6],[w3,w23,w1,w0,w6,w45],[w17,w3,w23,w1,w0,w6],[w11,w3,w1,w0,w6,w45],[w17,w11,w3,w1,w0,w6],[w76,w11,w3,w1,w0,w6],[w35,w11,w3,w1,w0,w6],[w11,w3,w1,w0,w64,w6],[w18,w11,w3,w1,w0,w6],[w212,w3,w2,w1,w0,w6],[w3,w2,w1,w0,w6,w213],[w3,w2,w72,w1,w0,w6],[w2,w1,w0,w6,w77,w5],[w144,w2,w1,w57,w6,w5],[w3,w2,w1,w38,w6,w82],[w214,w3,w2,w1,w6,w82],[w145,w3,w1,w0,w6,w5],[w146,w2,w51,w1,w0,w6],[w18,w215,w2,w1,w0,w6],[w84,w2,w51,w1,w0,w6],[w18,w216,w84,w2,w1,w0],[w18,w145,w3,w1,w0,w6],[w15,w8,w33,w1,w13,w5],[w15,w8,w55,w2,w0,w5],[w15,w8,w56,w2,w0,w5],[w15,w8,w10,w1,w0,w7],[w15,w10,w3,w19,w0,w7],[w15,w21,w10,w3,w0,w7],[w3,w2,w217,w1,w0,w5],[w15,w11,w3,w1,w0,w7],[w15,w3,w2,w1,w0,w50],[w15,w3,w2,w1,w97,w7],[w17,w15,w3,w23,w1,w0],[w17,w15,w11,w3,w1,w0],[w35,w15,w11,w3,w1,w0],[w15,w3,w2,w72,w1,w0],[w10,w85,w4,w1,w0,w7],[w147,w4,w3,w1,w0,w7],[w11,w4,w3,w98,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 17) (nx := s25_x_4) (decHints s25_P 16 [16356563406861350900,5169903617903116591,71434463]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_2 : List (List Nat) := [[w65,w3,w2,w1,w37,w5],[w4,w3,w2,w1,w0,w136],[w99,w3,w2,w1,w13,w5],[w99,w22,w3,w2,w1,w5],[w99,w3,w2,w1,w0,w7],[w10,w52,w3,w1,w0,w7],[w218,w3,w2,w1,w0,w5],[w52,w3,w39,w2,w0,w5],[w52,w3,w2,w19,w0,w7],[w21,w52,w3,w2,w0,w7],[w4,w3,w70,w19,w0,w7],[w21,w4,w3,w70,w0,w7],[w219,w3,w2,w1,w0,w5],[w10,w3,w86,w1,w0,w7],[w148,w4,w3,w1,w0,w7],[w10,w4,w19,w0,w12,w7],[w21,w10,w4,w0,w12,w7],[w220,w4,w2,w1,w0,w5],[w11,w4,w1,w0,w12,w7],[w4,w2,w1,w0,w12,w50],[w4,w2,w1,w12,w97,w7],[w17,w4,w23,w1,w0,w12],[w17,w11,w4,w1,w0,w12],[w35,w11,w4,w1,w0,w12],[w4,w2,w1,w0,w74,w9],[w4,w2,w72,w1,w0,w12],[w4,w2,w1,w0,w74],[w10,w4,w3,w26,w0,w7],[w100,w4,w3,w1,w0,w7],[w11,w4,w3,w29,w0,w5],[w4,w87,w55,w2,w0,w5],[w10,w4,w33,w26,w0,w5],[w8,w4,w55,w2,w139,w5],[w8,w56,w4,w2,w0,w221],[w8,w56,w4,w2,w222,w0],[w8,w10,w4,w26,w0,w7],[w8,w100,w4,w1,w0,w7],[w8,w11,w4,w26,w0,w5],[w8,w10,w4,w29,w0,w7],[w8,w11,w4,w29,w0,w5],[w8,w4,w223,w1,w0,w5],[w8,w10,w4,w19,w0,w7],[w8,w21,w10,w4,w0,w7],[w8,w4,w2,w1,w149,w7],[w8,w11,w4,w1,w0,w7],[w8,w4,w2,w1,w0,w50],[w8,w4,w71,w2,w1,w0],[w8,w11,w20,w4,w1,w0],[w8,w4,w23,w1,w0,w45],[w17,w8,w4,w23,w1,w0],[w8,w11,w4,w1,w0,w45],[w17,w8,w11,w4,w1,w0],[w8,w76,w11,w4,w1,w0],[w35,w8,w11,w4,w1,w0],[w8,w4,w2,w72,w1,w0],[w35,w11,w4,w3,w1,w0],[w10,w3,w150,w1,w0,w7],[w10,w4,w3,w1,w0,w224],[w117,w11,w4,w3,w1,w0],[w10,w3,w151,w1,w0,w7],[w152,w10,w4,w1,w0,w7],[w10,w3,w153,w1,w0,w7],[w10,w4,w3,w1,w0,w50],[w10,w58,w3,w1,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_2 : LevelN true s25_T 5 s25_d_5_2 := levelStep_fast (nl := 17) (nx := s25_x_4) (decHints s25_P 15 [17383617429675110447,18291370844409245650,2339588816231879]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_3 : List (List Nat) := [[w10,w4,w60,w1,w0,w7],[w10,w4,w3,w19,w38,w0],[w10,w3,w1,w0,w154,w7],[w155,w10,w4,w1,w0,w7],[w11,w4,w3,w53,w0,w5],[w225,w4,w3,w2,w0,w5],[w65,w54,w2,w1,w0,w5],[w65,w3,w2,w1,w57,w5],[w4,w226,w2,w1,w0,w5],[w4,w54,w2,w28,w0,w5],[w227,w4,w2,w28,w0,w5],[w76,w11,w4,w3,w28,w0],[w35,w11,w4,w3,w28,w0],[w4,w156,w2,w28,w0,w5],[w101,w4,w228,w2,w28,w0],[w101,w4,w156,w2,w28,w0],[w11,w4,w3,w39,w9,w5],[w4,w3,w39,w2,w45,w9],[w17,w4,w3,w39,w2,w9],[w229,w3,w39,w2,w0,w5],[w11,w4,w3,w157,w1,w5],[w4,w230,w2,w1,w0,w5],[w11,w4,w3,w19,w0,w5],[w231,w3,w2,w1,w0,w7],[w118,w4,w3,w2,w1,w7],[w11,w4,w3,w1,w0,w50],[w11,w4,w3,w19,w0,w7],[w21,w11,w4,w3,w0,w7],[w20,w4,w3,w1,w102,w9],[w118,w20,w4,w3,w2,w1],[w11,w4,w3,w71,w1,w0],[w232,w4,w71,w2,w1,w0],[w35,w4,w3,w71,w1,w0],[w103,w4,w23,w1,w0,w5],[w11,w103,w4,w1,w0,w5],[w17,w103,w4,w2,w1,w0],[w4,w78,w23,w1,w0,w5],[w17,w4,w119,w23,w1,w0],[w17,w4,w78,w23,w1,w0],[w11,w4,w3,w1,w0,w158],[w11,w4,w3,w72,w1,w0],[w11,w4,w78,w1,w0,w5],[w17,w11,w4,w119,w1,w0],[w17,w11,w4,w78,w1,w0],[w233,w11,w4,w3,w1,w0],[w11,w4,w234,w1,w0,w5],[w11,w3,w235,w1,w0,w5],[w11,w4,w3,w1,w0,w236],[w11,w4,w159,w1,w0,w5],[w35,w11,w4,w237,w1,w0],[w35,w11,w4,w159,w1,w0],[w35,w11,w4,w3,w238,w0],[w35,w11,w4,w3,w19,w0],[w11,w4,w54,w1,w0,w5],[w4,w2,w1,w77,w9,w5],[w17,w4,w2,w1,w77,w9],[w58,w54,w2,w1,w0,w5],[w25,w4,w2,w1,w77,w5],[w2,w1,w0,w77,w239,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_3 : LevelN true s25_T 5 s25_d_5_3 := levelStep_fast (nl := 17) (nx := s25_x_4) (decHints s25_P 5 [936993990791056415]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := ((s25_d_5_0 ++ s25_d_5_1) ++ (s25_d_5_2 ++ s25_d_5_3))
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append (LevelN_append s25_l_5_0 s25_l_5_1) (LevelN_append s25_l_5_2 s25_l_5_3))
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 251 = s25_d_5.length := by decide +kernel
def s25_d_6_0 : List (List Nat) := [[w8,w4,w2,w240,w1,w0,w5],[w8,w4,w2,w93,w1,w0,w5],[w8,w120,w4,w2,w1,w0,w5],[w8,w160,w4,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w241,w5],[w4,w3,w2,w93,w0,w9,w5],[w4,w3,w2,w1,w0,w242,w5],[w14,w120,w4,w3,w2,w0,w5],[w66,w4,w2,w49,w1,w0,w5],[w243,w4,w3,w2,w1,w0,w5],[w11,w4,w3,w49,w1,w0,w5],[w4,w3,w2,w244,w1,w0,w5],[w17,w4,w3,w2,w49,w1,w0],[w4,w3,w2,w245,w1,w0,w5],[w4,w60,w2,w49,w1,w0,w5],[w4,w3,w2,w246,w1,w0,w5],[w8,w4,w2,w1,w247,w0,w5],[w8,w69,w4,w2,w1,w0,w5],[w8,w4,w2,w1,w24,w0,w7],[w8,w121,w4,w2,w1,w0,w5],[w10,w4,w3,w1,w24,w0,w7],[w4,w3,w2,w1,w0,w248,w5],[w249,w4,w3,w2,w1,w0,w5],[w69,w22,w4,w3,w1,w0,w5],[w69,w4,w3,w1,w0,w7],[w4,w3,w2,w1,w250,w0,w5],[w4,w88,w2,w1,w24,w0,w5],[w4,w3,w39,w2,w24,w0,w5],[w4,w3,w251,w2,w1,w0,w5],[w4,w3,w2,w19,w24,w0,w7],[w21,w4,w3,w2,w24,w0,w7],[w121,w4,w3,w2,w1,w0,w7],[w4,w3,w2,w1,w252,w0,w7],[w66,w4,w2,w1,w24,w0,w5],[w4,w3,w2,w253,w1,w0,w5],[w4,w2,w1,w0,w81,w5],[w47,w4,w2,w1,w16,w0,w5],[w47,w4,w2,w1,w0,w13,w5],[w22,w47,w4,w2,w1,w0,w5],[w47,w4,w2,w1,w0,w7],[w47,w4,w2,w1,w0,w9,w5],[w25,w47,w4,w2,w1,w0,w5],[w8,w4,w2,w161,w1,w0,w5],[w4,w3,w2,w1,w0,w254,w5],[w255,w4,w3,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w79,w5],[w256,w4,w2,w1,w0,w79,w5],[w4,w3,w2,w1,w79,w13,w5],[w22,w4,w3,w2,w1,w79,w5],[w257,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w79,w7],[w8,w113,w4,w2,w1,w0,w5],[w113,w4,w2,w1,w0,w5],[w8,w32,w4,w2,w1,w0,w7],[w4,w258,w3,w2,w1,w0,w5],[w259,w4,w3,w2,w1,w0,w5],[w32,w4,w88,w2,w1,w0,w5],[w32,w4,w3,w2,w28,w0,w5],[w4,w260,w3,w2,w1,w0,w7],[w32,w4,w3,w2,w19,w0,w7],[w21,w32,w4,w3,w2,w0,w7],[w11,w32,w4,w3,w1,w0,w5],[w17,w32,w4,w3,w2,w1,w0],[w32,w4,w60,w2,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 137 [2381830262338990411,17976102492091386791,7426681917496314626,1215827363715571898,17335910443827266298,10732247755208716900,62789750927716895,3445269062321382141,17621226078995862268,4921363528327887634,3400796002455846447,9947172782109376323,3127693709505666485,13299045212018902409,18092078047654312413,3441298906309133705,17311621682357546798,1344]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := [[w8,w46,w4,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w6,w7],[w8,w4,w2,w44,w1,w0,w5],[w8,w34,w4,w2,w1,w0,w5],[w18,w8,w4,w2,w1,w0],[w4,w3,w2,w1,w162,w0,w5],[w18,w4,w3,w2,w1,w16,w0],[w4,w3,w2,w163,w1,w0,w5],[w10,w46,w4,w3,w1,w0,w5],[w10,w4,w3,w1,w0,w6,w7],[w18,w10,w4,w3,w2,w1,w0],[w46,w4,w3,w1,w0,w13,w5],[w18,w4,w3,w2,w1,w0,w13],[w75,w46,w4,w3,w2,w1,w0],[w4,w3,w2,w44,w1,w0,w7],[w34,w4,w3,w2,w1,w0,w7],[w4,w3,w2,w1,w38,w6,w7],[w30,w4,w3,w2,w1,w6,w7],[w4,w3,w2,w1,w0,w43,w7],[w4,w3,w2,w1,w0,w43],[w11,w4,w3,w1,w0,w6,w5],[w4,w3,w2,w44,w0,w9,w5],[w18,w4,w3,w2,w1,w0,w9],[w17,w4,w3,w2,w1,w0,w6],[w14,w34,w4,w3,w2,w0,w5],[w18,w14,w4,w3,w2,w1,w0],[w4,w3,w2,w1,w116,w0,w5],[w4,w3,w2,w94,w1,w0,w5],[w4,w3,w2,w51,w1,w0],[w3,w2,w1,w91,w0,w6,w5],[w3,w2,w98,w1,w0,w6,w5],[w3,w2,w1,w0,w122,w6,w5],[w3,w2,w140,w1,w0,w6,w5],[w18,w42,w3,w2,w1,w0,w6],[w3,w2,w164,w1,w0,w6,w5],[w3,w2,w1,w0,w6,w37,w5],[w3,w2,w1,w6,w37,w5],[w142,w3,w2,w1,w0,w6,w5],[w31,w3,w2,w1,w0,w6,w7],[w18,w31,w3,w2,w1,w0,w6],[w3,w2,w70,w1,w0,w6,w5],[w3,w2,w1,w0,w104,w6,w5],[w3,w2,w1,w95,w0,w6,w5],[w3,w2,w1,w95,w0,w5],[w27,w3,w2,w1,w0,w6,w7],[w18,w27,w3,w2,w1,w0,w6],[w2,w1,w16,w0,w6,w12,w5],[w10,w2,w1,w0,w6,w12,w5],[w46,w2,w1,w0,w6,w12,w5],[w2,w1,w0,w6,w12,w7],[w2,w1,w6,w12,w9,w5],[w2,w44,w1,w0,w6,w12,w5],[w34,w2,w1,w0,w6,w12,w5],[w18,w2,w1,w0,w6,w12],[w3,w2,w33,w1,w0,w6,w5],[w3,w2,w1,w26,w0,w6,w5],[w3,w2,w29,w1,w0,w6,w5],[w8,w3,w2,w1,w0,w6,w7],[w18,w8,w3,w2,w1,w0,w6],[w8,w2,w33,w1,w0,w6,w5],[w8,w2,w1,w26,w0,w6,w5],[w8,w2,w29,w1,w0,w6,w5],[w8,w2,w1,w0,w143,w6,w5],[w8,w2,w1,w0,w6,w5,w165]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 237 [2237371469280561968,5601561490515836950,14292290306677463838,13497192822414505925,795151911039480040,646467892639664930,17807188899733142411,9363574040667597559,1008439223781285355,9173002643423051699,17352609397281122299,4556370832552350477,14389593157400805220,10315770635254287036,18292865074636637427,16094674247998286820,5711847909081018688,17694418695585114911,11039463940846234448,4674577044031651663,6864962504402243429,6591286632910163440,18226313471299181380,6912759337356051461,14285195907401983473,14713292958590831820,17370443068018253086,2179847330218332189,3467199975069778399,16116395442697423135,2157756540841167361,937275462010625968]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_2 : List (List Nat) := [[w8,w2,w1,w16,w0,w6,w5],[w8,w10,w2,w1,w0,w6,w5],[w8,w46,w2,w1,w0,w6,w5],[w8,w2,w1,w0,w6,w5,w7],[w8,w2,w1,w0,w6,w7],[w8,w20,w2,w1,w0,w6],[w8,w2,w44,w1,w0,w6,w5],[w8,w34,w2,w1,w0,w6,w5],[w8,w2,w1,w0,w6,w5,w40],[w36,w8,w2,w1,w0,w6,w5],[w8,w2,w1,w0,w64,w6],[w18,w8,w2,w1,w0,w6,w5],[w18,w8,w2,w1,w0,w6],[w3,w2,w261,w1,w0,w6,w5],[w3,w2,w1,w262,w0,w6,w5],[w263,w3,w2,w1,w0,w6,w5],[w166,w3,w2,w1,w0,w6,w7],[w10,w3,w1,w16,w0,w6,w5],[w3,w2,w1,w0,w6,w73,w5],[w80,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w162,w0,w6,w5],[w264,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w16,w0,w64,w6],[w18,w3,w2,w1,w16,w0,w6],[w3,w2,w1,w0,w48,w6,w5],[w61,w3,w2,w1,w0,w6,w5],[w265,w3,w2,w1,w0,w6,w5],[w3,w2,w163,w1,w0,w6,w5],[w10,w46,w3,w1,w0,w6,w5],[w10,w3,w1,w0,w6,w5,w7],[w10,w3,w1,w0,w6,w7],[w10,w3,w2,w1,w0,w64,w6],[w18,w10,w3,w2,w1,w0,w6],[w46,w3,w1,w0,w6,w13,w5],[w3,w2,w1,w6,w13,w9,w5],[w3,w2,w53,w1,w0,w6,w5],[w59,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w0,w64,w6,w13],[w18,w3,w2,w1,w0,w6,w13],[w3,w2,w1,w266,w0,w6,w5],[w3,w267,w2,w1,w0,w6,w5],[w268,w46,w3,w2,w1,w0,w6],[w75,w46,w3,w2,w1,w0,w6],[w75,w3,w2,w1,w0,w6],[w34,w46,w3,w2,w1,w0,w5],[w3,w2,w19,w1,w0,w6,w5],[w21,w3,w2,w1,w0,w6,w5],[w30,w3,w2,w1,w0,w6,w5],[w30,w3,w2,w1,w6,w5],[w3,w2,w1,w0,w43,w6,w5],[w83,w3,w2,w1,w0,w6,w7],[w3,w2,w1,w0,w6,w9,w7],[w14,w3,w2,w1,w0,w6,w7],[w3,w2,w44,w1,w0,w6,w7],[w34,w3,w2,w1,w0,w6,w7],[w3,w2,w19,w1,w0,w6,w7],[w21,w3,w2,w1,w0,w6,w7],[w3,w2,w1,w38,w6,w7],[w30,w3,w2,w1,w0,w6,w7],[w30,w3,w2,w1,w6,w7],[w3,w2,w1,w0,w43,w6,w7],[w3,w2,w1,w0,w43,w6],[w3,w114,w2,w1,w0,w6],[w20,w3,w2,w1,w0,w6,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_2 : LevelN true s25_T 6 s25_d_6_2 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 233 [5070776726112390031,18270922398940252404,2158450470228533533,18068036071418971185,4705612782659453045,16081869655462395716,12328518886260755713,17774326410226758047,17671881100623553171,1287884410404904888,10661884625676093950,8873852641598968761,15616427950248614577,8866759164718436128,62922249876769582,1097507158210375894,7349101494454133689,8788668550001432923,6884306973290041467,4764231983580543224,2158355678965866975,10804873431703199586,17850121969060148146,10806302429031634189,12247457518399216507,6582893058209648507,2159396441115807967,13484304680332524466,11489230282982100471,10306763309956248101,16090272811569363120,2364620876576736017,182466280922914]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_3 : List (List Nat) := [[w14,w20,w3,w2,w1,w0,w6],[w20,w3,w2,w44,w1,w0,w6],[w34,w20,w3,w2,w1,w0,w6],[w3,w23,w1,w0,w6,w9,w5],[w11,w3,w2,w1,w0,w6,w5],[w11,w3,w1,w0,w6,w9,w5],[w11,w3,w1,w0,w6,w5],[w14,w3,w2,w1,w6,w9,w5],[w3,w2,w44,w0,w6,w9,w5],[w34,w3,w2,w0,w6,w9,w5],[w3,w2,w1,w0,w64,w6,w9],[w18,w3,w2,w1,w0,w6,w9],[w3,w2,w1,w0,w6,w45,w9],[w17,w3,w2,w1,w0,w6,w9],[w17,w3,w2,w1,w0,w6],[w3,w2,w62,w1,w0,w6,w5],[w14,w3,w2,w44,w0,w6,w5],[w14,w34,w3,w2,w0,w6,w5],[w14,w3,w2,w1,w0,w64,w6],[w18,w14,w3,w2,w1,w0,w6],[w3,w2,w1,w116,w0,w6,w5],[w34,w3,w2,w44,w1,w0,w5],[w34,w269,w2,w1,w0,w6,w5],[w34,w96,w2,w1,w0,w6,w5],[w96,w2,w1,w0,w6,w5],[w3,w2,w94,w1,w0,w6,w5],[w105,w3,w2,w1,w0,w6,w5],[w123,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w0,w270,w6,w5],[w54,w2,w1,w0,w6,w5],[w3,w2,w106,w1,w0,w6,w5],[w3,w2,w1,w0,w57,w6,w5],[w3,w2,w1,w57,w6,w5],[w3,w2,w1,w0,w271,w6,w5],[w89,w3,w2,w1,w0,w6,w5],[w3,w2,w107,w1,w0,w6,w5],[w108,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w0,w6,w82],[w84,w2,w1,w0,w6,w5],[w3,w2,w51,w1,w0,w6,w5],[w3,w2,w1,w167,w0,w6,w5],[w3,w2,w168,w1,w0,w6,w5],[w18,w146,w2,w1,w0,w6],[w18,w84,w3,w2,w1,w0,w6],[w18,w84,w2,w1,w0,w6],[w18,w3,w2,w51,w1,w0,w6],[w3,w2,w51,w1,w0,w6],[w18,w3,w2,w1,w167,w0,w6],[w18,w3,w2,w168,w1,w0,w6],[w18,w3,w2,w1,w0,w272,w6],[w15,w8,w2,w33,w1,w0,w5],[w15,w8,w2,w1,w26,w0,w5],[w15,w8,w2,w29,w1,w0,w5],[w15,w8,w2,w1,w16,w0,w5],[w15,w8,w10,w2,w1,w0,w5],[w15,w8,w2,w1,w13,w5],[w15,w8,w2,w1,w0,w7],[w15,w10,w3,w1,w16,w0,w5],[w15,w3,w2,w1,w0,w73,w5],[w15,w80,w3,w2,w1,w0,w5],[w15,w3,w2,w1,w0,w48,w5],[w61,w15,w3,w2,w1,w0,w5],[w15,w10,w3,w1,w0,w7],[w15,w3,w2,w1,w13,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_3 : LevelN true s25_T 6 s25_d_6_3 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 250 [11500810252463619231,2161517674748770814,17524032979171172162,12633474361846635274,3095998105388116401,2159229582072952313,16114756819349271155,18347627409038168833,792527182210216733,17451087605728770939,1137714222612221792,12759152517306100629,1007075537579023866,8874257965072310101,8871607141144474079,16981692520430286772,13743190249857604987,10324416912809246391,16077332493562245631,4904854902378724913,7473640547526620331,2158485799503262642,2586231797088287508,9507631507364508132,14263253922037898740,10067791808898371451,996155270525722491,4776895151674108751,132281898795935807,12968747478553997211,13257330339086270481,6607893564002420148,15128325165635657540,868133761585377947,8860462019096141602,12]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_4 : List (List Nat) := [[w15,w3,w2,w53,w1,w0,w5],[w15,w59,w3,w2,w1,w0,w5],[w15,w3,w2,w1,w0,w9,w7],[w15,w14,w3,w2,w1,w0,w7],[w15,w3,w2,w19,w1,w0,w7],[w15,w21,w3,w2,w1,w0,w7],[w15,w30,w3,w2,w1,w0,w7],[w15,w3,w23,w1,w0,w9,w5],[w15,w11,w3,w2,w1,w0,w5],[w15,w11,w3,w1,w0,w9,w5],[w15,w11,w3,w1,w0,w5],[w15,w14,w3,w2,w1,w9,w5],[w17,w15,w3,w2,w1,w0,w9],[w17,w15,w3,w2,w1,w0],[w15,w3,w2,w62,w1,w0,w5],[w85,w4,w2,w1,w16,w0,w5],[w10,w85,w4,w2,w1,w0,w5],[w85,w4,w2,w1,w0,w7],[w147,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w169,w0,w7],[w4,w3,w2,w273,w1,w0,w5],[w170,w4,w3,w2,w1,w0,w7],[w274,w4,w3,w2,w1,w0,w5],[w275,w4,w3,w2,w1,w0,w5],[w10,w68,w4,w3,w1,w0,w7],[w4,w276,w3,w2,w1,w0,w7],[w30,w68,w4,w3,w2,w1,w7],[w14,w4,w3,w2,w91,w0,w5],[w277,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w278,w5],[w4,w3,w2,w98,w0,w9,w5],[w279,w4,w3,w2,w1,w0,w122],[w4,w3,w2,w1,w280,w0,w5],[w42,w3,w2,w1,w67,w0,w5],[w4,w3,w2,w281,w1,w0,w5],[w42,w11,w4,w3,w1,w0,w5],[w17,w42,w4,w3,w2,w1,w0],[w282,w4,w3,w2,w1,w0,w5],[w283,w4,w3,w2,w1,w0,w5],[w42,w58,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w284,w5],[w285,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w37,w13,w5],[w22,w4,w3,w2,w1,w37,w5],[w286,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w37,w7],[w141,w4,w3,w2,w1,w0,w37],[w287,w4,w3,w2,w1,w0,w5],[w59,w4,w31,w3,w2,w0,w5],[w65,w31,w3,w2,w1,w0,w5],[w4,w3,w288,w2,w1,w0,w5],[w4,w31,w3,w2,w28,w0,w5],[w289,w4,w3,w2,w1,w0,w7],[w4,w31,w3,w2,w19,w0,w7],[w21,w4,w31,w3,w2,w0,w7],[w11,w4,w31,w3,w1,w0,w5],[w17,w4,w31,w3,w2,w1,w0],[w58,w31,w3,w2,w1,w0,w5],[w99,w3,w2,w1,w0,w5],[w10,w52,w3,w2,w1,w0,w5],[w52,w3,w2,w1,w0,w13,w5],[w22,w52,w3,w2,w1,w0,w5],[w52,w3,w2,w1,w0,w7],[w52,w3,w2,w41,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_4 : LevelN true s25_T 6 s25_d_6_4 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 172 [5827389714048238047,5827607308873887946,17348529435706335435,2361008053951363962,874822439384513823,17994608305472139839,2998161135456199949,5899664921971784767,17321114713230922227,5453811929683014586,2159446394460561252,16103670491666237013,16070547691116384784,13441216227418014048,1004507261153685360,16929981936179105590,15777165441914698251,6727589909513347200,13915861150956568863,8069039588767825100,18085681038266013424,17347614327936251473,5746509660302904070,4959577411077259188,348265050735]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_5 : List (List Nat) := [[w14,w52,w3,w2,w1,w0,w5],[w22,w4,w3,w70,w1,w0,w5],[w4,w3,w70,w1,w0,w7],[w4,w3,w2,w1,w0,w290,w5],[w291,w4,w3,w2,w1,w0,w5],[w3,w2,w1,w0,w104,w292,w5],[w293,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w104,w7],[w27,w10,w4,w3,w1,w0,w7],[w4,w3,w2,w1,w294,w0,w5],[w27,w4,w3,w2,w53,w0,w5],[w295,w4,w3,w2,w1,w0,w5],[w27,w65,w3,w2,w1,w0,w5],[w27,w4,w3,w39,w2,w0,w5],[w4,w3,w2,w1,w296,w0,w7],[w27,w4,w3,w2,w19,w0,w7],[w27,w21,w4,w3,w2,w0,w7],[w27,w3,w2,w1,w67,w0,w5],[w3,w86,w2,w1,w16,w0,w5],[w10,w3,w86,w2,w1,w0,w5],[w3,w86,w2,w1,w0,w7],[w148,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w171,w0,w7],[w4,w3,w2,w297,w1,w0,w5],[w172,w4,w3,w2,w1,w0,w7],[w298,w4,w3,w2,w1,w0,w5],[w4,w3,w299,w2,w1,w0,w5],[w10,w4,w90,w3,w1,w0,w7],[w300,w4,w3,w2,w1,w0,w7],[w10,w4,w1,w16,w0,w12,w5],[w4,w2,w1,w0,w12,w73,w5],[w80,w4,w2,w1,w0,w12,w5],[w4,w2,w1,w0,w48,w12,w5],[w61,w4,w2,w1,w0,w12,w5],[w10,w4,w1,w0,w12,w7],[w4,w2,w1,w12,w13,w9,w5],[w4,w2,w53,w1,w0,w12,w5],[w59,w4,w2,w1,w0,w12,w5],[w4,w2,w1,w0,w12,w9,w7],[w14,w4,w2,w1,w0,w12,w7],[w4,w2,w19,w1,w0,w12,w7],[w21,w4,w2,w1,w0,w12,w7],[w30,w4,w2,w1,w0,w12,w7],[w4,w23,w1,w0,w12,w9,w5],[w11,w4,w2,w1,w0,w12,w5],[w11,w4,w1,w0,w12,w9,w5],[w11,w4,w1,w0,w12,w5],[w14,w4,w2,w1,w12,w9,w5],[w17,w4,w2,w1,w0,w12,w9],[w17,w4,w2,w1,w0,w12],[w4,w2,w62,w1,w0,w12,w5],[w10,w4,w3,w33,w1,w0,w5],[w4,w3,w33,w1,w0,w13,w5],[w4,w3,w55,w2,w33,w0,w5],[w4,w3,w55,w2,w0,w5],[w56,w4,w3,w2,w33,w0,w5],[w56,w4,w3,w2,w0,w5],[w10,w4,w3,w2,w26,w0,w5],[w100,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w26,w0,w7],[w14,w4,w3,w2,w26,w0,w5],[w4,w3,w2,w1,w173,w0,w5],[w4,w3,w2,w29,w16,w0,w5],[w4,w3,w2,w29,w1,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_5 : LevelN true s25_T 6 s25_d_6_5 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 196 [13816421405668209941,13770875883944136143,1295543691915605378,8506723531217733993,10846282521909944543,12097777728084637192,14032995384370655855,17448550544560754539,17613389320345859597,5052463485115942413,11198480914314709884,1005779580534714611,2021795498875404193,1006431319743011151,1008541776347077878,3871795916066462727,1007031015571812124,18401954303398342423,5474247555829755652,16840576968152899483,17608862757636075216,17565110637539147638,13118810829667384560,16096693778665243596,17488239799426413936,8133403013364920162,134859617423192759,5730564388710452730,16079853933453315576,3971602193789072241,80067183]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_6 : List (List Nat) := [[w4,w3,w2,w29,w0,w9,w5],[w4,w3,w2,w1,w174,w0,w5],[w175,w4,w3,w2,w1,w0,w5],[w8,w10,w4,w3,w1,w0,w7],[w4,w3,w2,w1,w0,w124,w7],[w8,w11,w4,w3,w1,w0,w5],[w17,w8,w4,w3,w2,w1,w0],[w4,w87,w2,w33,w1,w0,w5],[w4,w87,w2,w29,w1,w0,w5],[w8,w301,w4,w2,w1,w0,w5],[w8,w302,w4,w2,w1,w0,w5],[w8,w303,w4,w2,w1,w0,w5],[w8,w4,w87,w2,w1,w0,w7],[w4,w2,w33,w1,w26,w0,w5],[w8,w10,w4,w33,w1,w0,w5],[w8,w4,w33,w1,w0,w13,w5],[w8,w4,w55,w2,w33,w0,w5],[w8,w4,w55,w2,w1,w0,w5],[w8,w4,w55,w2,w0,w5],[w8,w4,w2,w1,w304,w0,w5],[w8,w56,w4,w2,w33,w0,w5],[w8,w56,w4,w2,w1,w0,w5],[w8,w56,w4,w2,w0,w5],[w8,w305,w4,w2,w1,w0,w5],[w4,w2,w29,w1,w26,w0,w5],[w8,w4,w2,w26,w16,w0,w5],[w8,w10,w4,w2,w26,w0,w5],[w8,w100,w4,w2,w1,w0,w5],[w8,w4,w2,w1,w26,w0,w7],[w8,w20,w4,w2,w1,w26,w0],[w8,w4,w2,w26,w0,w9,w5],[w8,w14,w4,w2,w26,w0,w5],[w8,w4,w2,w1,w173,w0,w5],[w8,w4,w2,w29,w16,w0,w5],[w8,w10,w4,w2,w29,w0,w5],[w8,w4,w2,w29,w1,w0,w7],[w8,w20,w4,w2,w29,w1,w0],[w8,w4,w2,w29,w0,w9,w5],[w8,w14,w4,w2,w29,w0,w5],[w8,w306,w4,w2,w1,w0,w5],[w8,w4,w2,w307,w1,w0,w5],[w8,w308,w4,w2,w1,w0,w5],[w8,w4,w2,w1,w174,w0,w5],[w8,w10,w4,w1,w16,w0,w5],[w8,w4,w2,w1,w0,w73,w5],[w8,w80,w4,w2,w1,w0,w5],[w8,w175,w4,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w48,w5],[w61,w8,w4,w2,w1,w0,w5],[w8,w10,w4,w1,w0,w5,w7],[w8,w10,w4,w1,w0,w7],[w8,w4,w2,w1,w13,w9,w5],[w8,w4,w2,w53,w1,w0,w5],[w8,w59,w4,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w124,w5],[w8,w4,w2,w19,w1,w0,w5],[w8,w21,w4,w2,w1,w0,w5],[w8,w30,w4,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w124,w7],[w8,w125,w4,w2,w1,w0,w7],[w8,w4,w2,w1,w0,w9,w7],[w8,w14,w4,w2,w1,w0,w7],[w8,w4,w2,w19,w1,w0,w7],[w8,w21,w4,w2,w1,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_6 : LevelN true s25_T 6 s25_d_6_6 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 123 [6619249283217838415,5843067658354904859,1006734791459256255,5978175574268398471,134935323339848303,16072967701829475067,3600715024241457264,9736210989896823583,17892666068327332031,11239699697167718482,6516579741388290927,18209054338125855855,4160397636321146653,5412443599372497867,17330378319879680843,16479193665605670941,16094664360173718320,1007887948755287152,2158546968860904407,24]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_7 : List (List Nat) := [[w8,w30,w4,w2,w1,w0,w7],[w8,w20,w4,w2,w1,w0,w9],[w8,w14,w20,w4,w2,w1,w0],[w8,w4,w23,w1,w0,w9,w5],[w8,w11,w4,w2,w1,w0,w5],[w8,w11,w4,w1,w0,w9,w5],[w8,w11,w4,w1,w0,w5],[w8,w14,w4,w2,w1,w9,w5],[w8,w4,w2,w1,w0,w45,w9],[w17,w8,w4,w2,w1,w0,w9],[w17,w8,w4,w2,w1,w0],[w8,w4,w2,w62,w1,w0,w5],[w8,w4,w2,w1,w0,w309,w5],[w8,w105,w4,w2,w1,w0,w5],[w8,w123,w4,w2,w1,w0,w5],[w8,w115,w4,w2,w1,w0,w5],[w115,w4,w2,w1,w0,w5],[w8,w4,w2,w106,w1,w0,w5],[w8,w4,w2,w1,w0,w57,w5],[w8,w89,w4,w2,w1,w0,w5],[w8,w4,w2,w107,w1,w0,w5],[w8,w108,w4,w2,w1,w0,w5],[w3,w2,w1,w67,w16,w0,w5],[w66,w4,w2,w1,w16,w0,w5],[w4,w54,w2,w1,w16,w0,w5],[w3,w2,w1,w16,w310,w0,w5],[w311,w4,w2,w1,w16,w0,w5],[w11,w4,w3,w1,w0,w5],[w4,w3,w2,w1,w312,w0,w5],[w126,w3,w2,w1,w16,w0,w5],[w4,w127,w2,w1,w16,w0,w5],[w4,w3,w176,w1,w16,w0,w5],[w4,w3,w2,w1,w313,w0,w5],[w10,w4,w177,w3,w1,w0,w7],[w10,w3,w150,w2,w1,w0,w5],[w10,w4,w178,w3,w1,w0,w7],[w10,w22,w4,w3,w1,w48,w5],[w10,w11,w4,w3,w1,w0,w5],[w10,w4,w3,w1,w0,w48,w7],[w117,w10,w4,w3,w2,w1,w0],[w11,w4,w3,w1,w0,w48,w5],[w4,w3,w2,w1,w0,w314,w48],[w117,w4,w3,w2,w1,w0,w48],[w10,w3,w2,w151,w1,w0,w5],[w152,w10,w4,w2,w1,w0,w5],[w10,w4,w3,w179,w1,w0,w7],[w10,w22,w4,w3,w1,w9,w5],[w10,w4,w3,w180,w1,w0,w7],[w10,w125,w4,w3,w1,w0,w7],[w10,w4,w83,w3,w1,w0,w7],[w10,w4,w3,w1,w0,w9,w7],[w25,w10,w4,w3,w1,w0,w7],[w10,w4,w3,w19,w0,w7],[w21,w10,w4,w3,w1,w0,w7],[w21,w10,w4,w3,w0,w7],[w10,w4,w3,w1,w38,w0,w7],[w30,w10,w4,w3,w1,w0,w7],[w17,w10,w4,w3,w2,w1,w0],[w10,w58,w3,w2,w1,w0,w5],[w10,w4,w60,w2,w1,w0,w5],[w4,w3,w2,w315,w1,w0,w5],[w10,w89,w4,w3,w1,w0,w5],[w316,w4,w3,w2,w1,w0,w5],[w10,w126,w3,w2,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_7 : LevelN true s25_T 6 s25_d_6_7 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 144 [13806883021464223119,18190284958735015422,12393747827480489942,14343394964411412959,17003511486516949199,4392971723226267583,1108153530611519435,13339908287966786310,17567264468827336956,13551239379808903181,3241398554928153065,14249549609765202812,2160051805061249733,10511182856092507929,9136268971018667970,17926217421683641436,18286796465455782173,13793103574769366807,17708856719163530739,5497836265944337468,14922710305266660255,2879436084349892548,12803928899766830239,1472]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_8 : List (List Nat) := [[w10,w4,w127,w2,w1,w0,w5],[w317,w4,w3,w2,w1,w0,w13],[w3,w318,w2,w1,w0,w13,w5],[w11,w4,w3,w1,w0,w13,w5],[w4,w3,w2,w53,w0,w9,w5],[w17,w4,w3,w2,w1,w0,w13],[w11,w4,w3,w1,w13,w9,w5],[w4,w3,w2,w53,w13,w9,w5],[w59,w4,w3,w2,w13,w9,w5],[w4,w3,w2,w1,w13,w45,w9],[w17,w4,w3,w2,w1,w13,w9],[w4,w3,w62,w1,w0,w13,w5],[w14,w59,w4,w3,w2,w0,w5],[w3,w2,w1,w319,w0,w13,w5],[w320,w4,w2,w1,w0,w13,w5],[w4,w3,w2,w53,w0,w73,w5],[w321,w4,w3,w2,w1,w0,w13],[w61,w59,w4,w3,w2,w0,w5],[w4,w3,w2,w1,w0,w322,w5],[w323,w4,w3,w2,w1,w0,w5],[w4,w54,w2,w1,w0,w13,w5],[w4,w3,w106,w1,w0,w13,w5],[w4,w3,w2,w1,w57,w13,w5],[w4,w3,w2,w1,w0,w324,w5],[w4,w3,w2,w1,w0,w325,w5],[w89,w4,w3,w1,w0,w13,w5],[w65,w3,w2,w1,w0,w5,w40],[w36,w65,w3,w2,w1,w0,w5],[w4,w88,w2,w1,w0,w5,w40],[w36,w4,w88,w2,w1,w0,w5],[w36,w4,w3,w2,w28,w0,w5],[w326,w4,w3,w2,w28,w0,w5],[w4,w327,w3,w2,w28,w0,w5],[w11,w4,w3,w28,w0,w5],[w4,w3,w2,w328,w28,w0],[w101,w4,w3,w2,w28,w0,w5],[w101,w4,w3,w2,w28,w0],[w4,w3,w39,w2,w9,w5],[w4,w3,w39,w2,w0,w5,w40],[w4,w3,w39,w2,w329,w0,w5],[w330,w4,w3,w39,w2,w0,w5],[w4,w3,w39,w2,w0,w5,w331],[w4,w3,w2,w157,w1,w9,w5],[w22,w11,w4,w3,w1,w9,w5],[w22,w4,w3,w2,w1,w45,w9],[w17,w22,w4,w3,w2,w1,w9],[w4,w3,w2,w332,w1,w0,w5],[w22,w105,w4,w3,w1,w0,w5],[w333,w4,w3,w2,w1,w0,w5],[w22,w4,w54,w2,w1,w0,w5],[w22,w4,w3,w2,w1,w57,w5],[w3,w2,w1,w67,w0,w5,w7],[w66,w4,w2,w1,w0,w5,w7],[w181,w4,w3,w2,w1,w0,w5],[w11,w4,w3,w1,w0,w5,w7],[w4,w3,w2,w19,w0,w9,w5],[w4,w3,w2,w1,w0,w50,w5],[w4,w3,w2,w1,w0,w182,w5],[w14,w21,w4,w3,w2,w0,w5],[w58,w3,w2,w1,w0,w5,w7],[w4,w60,w2,w1,w0,w5,w7],[w4,w3,w128,w1,w0,w5,w7],[w4,w3,w2,w1,w183,w0,w5],[w4,w3,w2,w1,w0,w97,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_8 : LevelN true s25_T 6 s25_d_6_8 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 121 [12848528913984196444,3949495186200381894,8284318261131833355,11574777922992020976,11664071706726495007,16076473113096363506,1007241571496490368,1982412531598072920,6493619119728751391,1088607731348578783,14954217887155466726,9952383983948402168,2161234871064306143,11664177495083380922,9345163207282391496,11664133366043577093,12754126761760600752,836818301101805047,17846200657413582071,11542739281933]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_9 : List (List Nat) := [[w4,w3,w2,w1,w0,w184,w5],[w4,w3,w2,w1,w334,w0,w7],[w335,w4,w3,w2,w1,w0,w7],[w4,w3,w2,w1,w0,w149,w7],[w3,w153,w2,w1,w0,w7],[w4,w3,w2,w1,w336,w0,w7],[w337,w4,w3,w2,w1,w0,w7],[w4,w3,w2,w1,w0,w338,w7],[w4,w83,w3,w2,w1,w38,w0],[w3,w2,w1,w67,w0,w7],[w66,w4,w2,w1,w0,w7],[w181,w4,w3,w2,w1,w0,w7],[w4,w3,w2,w41,w1,w9,w7],[w11,w4,w3,w1,w0,w9,w7],[w11,w4,w3,w1,w0,w7],[w14,w4,w3,w2,w1,w9,w7],[w4,w3,w2,w19,w0,w9,w7],[w21,w4,w3,w2,w0,w9,w7],[w4,w3,w2,w1,w0,w50,w9],[w4,w3,w2,w1,w0,w50,w7],[w4,w3,w2,w1,w0,w50],[w35,w4,w3,w2,w1,w0,w9],[w339,w4,w3,w2,w1,w0,w7],[w340,w4,w3,w2,w1,w0,w7],[w4,w3,w2,w1,w0,w182,w7],[w14,w25,w4,w3,w2,w1,w7],[w14,w4,w3,w2,w19,w0,w7],[w14,w21,w4,w3,w2,w0,w7],[w58,w3,w2,w1,w0,w7],[w4,w60,w2,w1,w0,w7],[w4,w3,w128,w1,w0,w7],[w4,w3,w2,w1,w183,w0,w7],[w4,w3,w2,w1,w0,w97,w7],[w21,w4,w3,w2,w19,w1,w0],[w4,w3,w2,w19,w1,w38,w0],[w21,w4,w3,w180,w1,w0,w7],[w4,w3,w2,w1,w0,w184,w7],[w3,w2,w1,w0,w154,w7],[w155,w4,w2,w1,w0,w7],[w4,w3,w2,w1,w0,w341,w7],[w342,w4,w3,w2,w1,w0,w7],[w4,w3,w2,w1,w343,w0,w7],[w4,w3,w2,w344,w1,w0,w7],[w20,w3,w2,w1,w67,w0],[w66,w20,w4,w2,w1,w0],[w20,w4,w3,w1,w102,w0],[w20,w4,w3,w2,w41,w1,w9],[w4,w3,w71,w2,w1,w0,w9],[w4,w3,w71,w2,w1,w0],[w11,w20,w4,w3,w1,w0,w9],[w11,w20,w4,w3,w1,w0],[w14,w20,w4,w3,w2,w1,w9],[w14,w25,w20,w4,w3,w2,w1],[w20,w58,w3,w2,w1,w0],[w20,w4,w60,w2,w1,w0],[w3,w2,w1,w67,w0,w5,w40],[w66,w4,w2,w1,w0,w5,w40],[w4,w3,w2,w1,w102,w9,w5],[w118,w4,w3,w2,w1,w5],[w103,w4,w2,w1,w0,w9,w5],[w109,w4,w3,w23,w1,w0,w5],[w11,w109,w4,w3,w1,w0,w5],[w17,w109,w4,w3,w2,w1,w0],[w4,w110,w3,w23,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_9 : LevelN true s25_T 6 s25_d_6_9 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 242 [13813942259800391367,5268631644115967480,10318867323418494788,14971307414722414064,12751032798428738095,16102264018530335503,18062942732615217329,7999798523201452736,7731733545124306429,3106903985394659807,12464398822902045852,11298395049122144735,11289673934934741471,845825466019310700,17478715737288915899,10439118928731774215,8583398480554170355,2375567568320571306,8773715306104900764,5545216330184744012,6582911954759875372,10439285852666695903,18229232942416981110,14247998558407765131,3228220989115511490,13519621323856805071,13172394751344636878,18070531241152290288,14318826387023834199,12569413460022393546,8138781615774094463,9204509705285413979,15968389857745511156,15614507094088790495,3010322119728638]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_10 : List (List Nat) := [[w11,w4,w110,w3,w1,w0,w5],[w17,w4,w110,w3,w2,w1,w0],[w4,w3,w23,w1,w0,w45],[w17,w4,w3,w23,w1,w0,w5],[w17,w4,w3,w23,w1,w0],[w11,w4,w3,w2,w1,w0,w45],[w17,w11,w4,w3,w2,w1,w0],[w76,w11,w4,w3,w2,w1,w0],[w35,w11,w4,w3,w2,w1,w0],[w61,w11,w4,w3,w1,w9,w5],[w76,w11,w4,w3,w1,w0,w9],[w35,w11,w4,w3,w1,w0,w9],[w14,w11,w4,w3,w1,w0,w5],[w11,w4,w3,w1,w0,w45],[w17,w11,w4,w3,w1,w0,w5],[w17,w11,w4,w3,w1,w0],[w11,w4,w345,w3,w1,w0,w5],[w346,w11,w4,w3,w1,w0,w5],[w347,w11,w4,w3,w1,w0,w5],[w11,w4,w348,w3,w1,w0,w5],[w61,w11,w4,w3,w1,w0,w5],[w76,w11,w4,w3,w1,w0],[w11,w4,w3,w1,w0,w5,w349],[w35,w11,w4,w3,w1,w0,w5],[w35,w11,w4,w3,w1,w0],[w36,w11,w4,w3,w1,w0,w5],[w11,w4,w3,w1,w0,w5,w63],[w17,w14,w4,w3,w2,w1,w0],[w4,w3,w2,w62,w1,w9,w5],[w4,w54,w2,w1,w0,w9,w5],[w4,w3,w2,w107,w0,w9,w5],[w4,w3,w2,w1,w0,w9,w158],[w4,w78,w2,w1,w0,w9,w5],[w17,w4,w119,w2,w1,w0,w9],[w17,w4,w78,w2,w1,w0,w9],[w4,w3,w2,w72,w1,w0,w9],[w4,w3,w2,w72,w1,w0],[w14,w3,w350,w2,w1,w0,w5],[w25,w4,w3,w2,w62,w1,w5],[w14,w108,w4,w3,w2,w0,w5],[w36,w58,w3,w2,w1,w0,w5],[w36,w4,w60,w2,w1,w0,w5],[w25,w4,w54,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w351,w5],[w4,w3,w2,w352,w1,w0,w5],[w4,w2,w1,w0,w77,w5],[w353,w4,w3,w2,w1,w0,w5],[w144,w4,w2,w1,w0,w57,w5],[w354,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w355,w0,w5],[w4,w3,w2,w356,w1,w0,w5],[w185,w4,w3,w2,w1,w0,w5],[w185,w4,w3,w1,w0,w5],[w4,w3,w2,w1,w357,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_10 : LevelN true s25_T 6 s25_d_6_10 := levelStep_fast (nl := 251) (nx := s25_x_5) (decHints s25_P 205 [11285111430180740252,18072679896797245663,9208486829947320589,17782124753867368134,838151970551357302,13906499513625038748,18058452587363658779,16117527094064082140,13905648633292177585,17148573162371494367,17420450766710161887,13832226466762009629,2161397700819220212,13970107708768983884,12404315005248315637,16112799875074804751,15856907074150855985,17359909605009530366,16117290124988877853,12640597250988690369,9218244043299859185,808254884757655303,4967674637495081995,17513157598700614111,17014022980782508829,12591448196701353599,800789089792947119,17672405105449760011,16069048028290692332,14991911962421361713,2257804196470456079,17938113228544405744,1007329330307218613,12420005341904788649,12819977696890117915,433]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := (((s25_d_6_0 ++ s25_d_6_1) ++ (s25_d_6_2 ++ (s25_d_6_3 ++ s25_d_6_4))) ++ ((s25_d_6_5 ++ (s25_d_6_6 ++ s25_d_6_7)) ++ (s25_d_6_8 ++ (s25_d_6_9 ++ s25_d_6_10))))
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append (LevelN_append (LevelN_append s25_l_6_0 s25_l_6_1) (LevelN_append s25_l_6_2 (LevelN_append s25_l_6_3 s25_l_6_4))) (LevelN_append (LevelN_append s25_l_6_5 (LevelN_append s25_l_6_6 s25_l_6_7)) (LevelN_append s25_l_6_8 (LevelN_append s25_l_6_9 s25_l_6_10))))
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 694 = s25_d_6.length := by decide +kernel
def s25_d_7_0 : List (List Nat) := [[w8,w4,w2,w49,w1,w0,w5],[w4,w3,w2,w93,w1,w0,w5],[w120,w4,w3,w2,w1,w0,w5],[w160,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w49,w41,w1,w0,w5],[w4,w3,w2,w49,w1,w0,w9,w5],[w14,w4,w3,w2,w49,w1,w0,w5],[w25,w4,w3,w2,w49,w1,w0,w5],[w8,w4,w2,w1,w24,w0,w5],[w10,w4,w3,w2,w1,w24,w0,w5],[w69,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w24,w0,w13,w5],[w22,w4,w3,w2,w1,w24,w0,w5],[w4,w3,w2,w1,w24,w0,w7],[w4,w3,w2,w41,w1,w24,w0,w5],[w14,w4,w3,w2,w1,w24,w0,w5],[w121,w4,w3,w2,w1,w0,w5],[w47,w4,w2,w1,w0,w5],[w4,w3,w2,w161,w1,w0,w5],[w4,w3,w2,w1,w0,w79,w5],[w8,w32,w4,w2,w1,w0,w5],[w32,w4,w3,w2,w1,w16,w0,w5],[w32,w4,w3,w2,w1,w0,w13,w5],[w22,w32,w4,w3,w2,w1,w0,w5],[w32,w4,w3,w2,w1,w0,w7],[w32,w4,w3,w2,w1,w0,w9,w5],[w25,w32,w4,w3,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w6,w5],[w4,w3,w2,w1,w16,w0,w6,w5],[w10,w4,w3,w2,w1,w0,w6,w5],[w4,w3,w2,w1,w0,w6,w13,w5],[w46,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w6,w7],[w4,w3,w2,w1,w0,w6,w9,w5],[w14,w4,w3,w2,w1,w0,w6,w5],[w4,w3,w2,w44,w1,w0,w5],[w34,w4,w3,w2,w1,w0,w5],[w18,w4,w3,w2,w1,w0],[w42,w3,w2,w1,w0,w6,w5],[w31,w3,w2,w1,w0,w6,w5],[w27,w3,w2,w1,w0,w6,w5],[w2,w1,w0,w6,w12,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_0 : LevelN true s25_T 7 s25_d_7_0 := levelStep_fast (nl := 694) (nx := s25_x_6) (decHints s25_P 1085 [1491502855941214683,212877619277978443,4831007643159384027,8266768856451511860,13283468878222338918,16111512231078788338,7967113932872793744,3431937229011889926,7465127085820318386,7395104901081550598,1004778396879228406,1949619993401773834,8469117464650763311,839466895881189273,1006097951507835403,12894545564376917530,7791052339486793228,13182864806876739478,12699981811597636193,14408809696592315122,15789089990148840885,18338459612906110385,3765870755221410980,9625996925552615273,305990720795666008,9214917713281986746,8958207831185666494,17781611441478038415,6981971117709289027,10024490636334811382,2280215816406874290,5906279558993622005,6582291570675126155,795845176591441803,16001124194229261963,17320691920366102938,7641214001977296707,17866377215380729261,1590081948397007071,6149541411937182993,17910581857460556260,14919848463056974349,17356667213711614175,16439812858405667918,13649238843904671077,3110692349629400453,16096974026523736623,14802442060908069633,14729530102189446758,9606210945647400031,2159304460736526735,6958222720689147776,134925517331545782,15842359149131070906,1494547873220374801,2139548760575074049,1006712284914851249,17728859527575506921,10835864073646503523,17356769552723047409,12912739498150862333,2856120195606437704,795882984462416050,6864201762545487247,2157806821514715893,18027793043353972017,8498739782945489181,1737859206769669135,3323007654723443480,17939171799536504848,1232294964216416319,15462708634300662580,7582364191422818811,11490615667626224534,7595656082340207092,16616135611537525239,1953202581967049649,2157429426717562667,2189799587429681986,17563914924619426591,4261570871077412681,12865427512842986418,12917247592868514600,2440707161797908979,17987133241546029237,10019288683496049557,4308934846627646219,7595632767077655007,7393053076513071083,17787513253391416025,7362090590070532576,11488857819534876175,11026623630130752382,7578364231985859488,8453740870265019166,12734501412142170015,11331604108042958496,3215318471979954591,3593606468848460386,2460845717089214643,11460880333249182180,11498245235419771094,12658229954062834171,12730298391181785776,16229605549977499242,17586912488982256305,4299692026107112234,13453289627003301905,2612865267283963914,1445086696442014481,3593662584872583391,1421658853308308158,7398194875281301249,4909558970158283446,1448675503311137554,1246476011490853087,16089943377218641396,5720712759174493760,6864644810505195001,17775426272223052877,16221475344521711508,4746545800570355969,254284]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_1 : List (List Nat) := [[w8,w3,w2,w1,w0,w6,w5],[w8,w2,w1,w0,w6,w5],[w166,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w16,w0,w6,w5],[w10,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w0,w6,w13,w5],[w46,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w0,w6,w5,w7],[w3,w2,w1,w0,w6,w7],[w20,w3,w2,w1,w0,w6],[w3,w2,w1,w0,w6,w9,w5],[w14,w3,w2,w1,w0,w6,w5],[w3,w2,w44,w1,w0,w6,w5],[w34,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w0,w6,w5,w40],[w36,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w0,w6,w5,w63],[w3,w2,w1,w0,w64,w6],[w18,w3,w2,w1,w0,w6,w5],[w18,w3,w2,w1,w0,w6],[w3,w2,w1,w0,w6,w5],[w15,w8,w2,w1,w0,w5],[w15,w3,w2,w1,w16,w0,w5],[w15,w10,w3,w2,w1,w0,w5],[w15,w3,w2,w1,w0,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_1 : LevelN true s25_T 7 s25_d_7_1 := levelStep_fast (nl := 694) (nx := s25_x_6) (decHints s25_P 980 [10014514336050920208,12845437192593059755,12889585442909956890,4689588552948898586,18067473772574326623,16130537186803791133,15779644745555330385,15842477055392021647,4561177851305349039,864055324345048589,4899987936980707060,1604233503417676223,5114597941304221499,1316213350565396395,4689468706715775403,16410465353624918710,5693081814512169968,2841602822266447600,13096269786327972731,2157239872169619738,2159020213071867894,4317538341944275495,3971598425272860479,7857720576254758715,1923506534350714815,4251546610949962496,17973590115805085499,12391256985816854683,7687955392776318063,16102337282737380854,2342398900466945905,12622392916042446770,17542047470512962293,7184286380782749469,4909045941995175279,16301660749580812610,15850339434842535859,17328452444366549538,2157923009178860518,17598734407951693448,14122548759493997749,13041286024983953775,2460623145458875207,13583383533279211355,3240260475251652792,16094592972426162722,2158229034094162321,4268894283630349129,16488797419876514530,17492402099798533042,14709359807458660135,4674484288614318832,13100754749810281983,17856610835514459379,17950768066212167670,12714489461279334879,17483500531693819550,17849069204391737885,2158273916260473373,7390533363695185770,16070266169826442025,17295844577412706384,17987904320961634188,2159105600555559453,17562809152006321877,10405047954550232861,10511163725231390473,7380853572338355455,18068056734493691819,7366612391643003836,12621258457530435984,16090501443654913015,2262605262229467297,12860895237672035940,16319675174569097139,14769469401240468226,17616693146189719478,8863686288549559111,34757190849311199,3959833646577182331,322895447544504955,2158270628862039060,13483205227900428187,4621417347857646050,17806984719963897758,2282189350789128011,2462538668171791863,2157683675822420454,7935877035475394458,5709271252356633670,13970020758105339827,2612861025663490336,16319773060892402244,17616712171198216113,15258722393082043421,13544494248619679216,8943576799336430349,12628325225602087199,2252998140937494338,4855408120874262345,2157459238048523334,17430779871460527479,7574960143861931921,2178455862414287390,2162328408462090720,16223758240404349414,1295279531668660491,16073904255640140607,17834170900905270209,4611945631752409011,15841381031870786804,17407243497913302427,6120639041039954322,2159615667366874892,15667339761307033645,1288578909516908246,4403939953765318175,18311398348818797023,13891829005030460484,17348726733982735863,16072519138040778800,54045192450277057,15122813572193455104,13874778964328679415,38620448]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_2 : List (List Nat) := [[w15,w3,w2,w1,w0,w7],[w15,w3,w2,w1,w0,w9,w5],[w15,w14,w3,w2,w1,w0,w5],[w85,w4,w2,w1,w0,w5],[w4,w3,w2,w358,w1,w0,w5],[w4,w3,w2,w1,w169,w0,w5],[w170,w4,w3,w2,w1,w0,w5],[w68,w4,w3,w2,w1,w16,w0,w5],[w10,w68,w4,w3,w2,w1,w0,w5],[w68,w4,w3,w2,w1,w0,w7],[w4,w3,w2,w1,w91,w0,w5],[w4,w3,w2,w98,w1,w0,w5],[w4,w3,w2,w1,w0,w122,w5],[w42,w4,w3,w2,w41,w1,w0,w5],[w42,w4,w3,w2,w1,w0,w9,w5],[w14,w42,w4,w3,w2,w1,w0,w5],[w25,w42,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w164,w1,w0,w5],[w4,w3,w2,w1,w0,w37,w5],[w4,w31,w3,w2,w1,w16,w0,w5],[w4,w31,w3,w2,w1,w0,w13,w5],[w22,w4,w31,w3,w2,w1,w0,w5],[w4,w31,w3,w2,w1,w0,w7],[w4,w31,w3,w2,w1,w0,w9,w5],[w25,w4,w31,w3,w2,w1,w0,w5],[w52,w3,w2,w1,w0,w5],[w4,w3,w2,w70,w1,w0,w5],[w4,w3,w2,w1,w0,w104,w5],[w27,w10,w4,w3,w2,w1,w0,w5],[w27,w4,w3,w2,w1,w0,w13,w5],[w27,w22,w4,w3,w2,w1,w0,w5],[w27,w4,w3,w2,w1,w0,w7],[w27,w4,w3,w2,w41,w1,w0,w5],[w14,w27,w4,w3,w2,w1,w0,w5],[w3,w86,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w5],[w4,w3,w2,w359,w1,w0,w5],[w4,w3,w2,w1,w171,w0,w5],[w172,w4,w3,w2,w1,w0,w5],[w4,w90,w3,w2,w1,w16,w0,w5],[w10,w4,w90,w3,w2,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_2 : LevelN true s25_T 7 s25_d_7_2 := levelStep_fast (nl := 694) (nx := s25_x_6) (decHints s25_P 1012 [16495834293304802274,2458416040664817858,17706695643304424882,13605902042250853661,66671987968954869,1004808615733549417,17347985740152233893,18238998809836055837,13389728487593533919,3323078045217976334,16951019027217428715,66101105106674143,17717687652254290463,17438749055026744605,1007487860357996417,3323076541118799797,16435913302964560128,2160972316225732113,4746932674517589870,7342026296199618036,459376337390835350,10570425181589706736,7392261220571261303,13194391381336414288,7416212655165267825,10838370659148499200,10837679123836917893,12682249156313196800,36588319037656562,2158943200060865851,18434277999552362206,4916568222798413341,17978221148995367731,16275881158283671447,12830506782996083244,2521485798794805800,16071929346779111259,13045254631456067744,17897550692357639665,1946383929516066317,6903913434677768671,3136753795520751977,8680121987411314519,1005623089360997880,837717149495612747,5954004084756183563,17421446633950671279,9351853634642848269,12808739234848557143,12255998783224197554,2158808277238013707,16076540158989501823,17823170476333815281,14924354941365759773,2158679077760107819,10771862773670301919,6365091709224613526,13101734193841133528,2157373057033889234,3287822040891056127,11298620724289076421,9428319161015260822,3311096662848305237,16104856734492974864,588611714076766978,206896932893512968,3311782490366062773,13115290668029136912,3311579501618540018,3310913197570543760,13021582402393591840,206984384460740415,12695067566548565940,3696362783159614259,15385439613803561695,1360069692644929013,16221510528463809808,2166764001321492065,16077309784447078677,6980334428659758432,4696679782827503093,13119794148793311044,17768554186782354929,6906367152247272221,1360012439795252309,9731923176522107848,12767135477623392444,17312364240782953376,7575610290782300449,9860664751016465805,8506727266612238421,1360035607847448055,13426779151773925886,9614377260954919088,5985056503421394876,3311693988265333471,1359811256847244050,1378910142734512628,17652751285807422296,13617605420733714733,17704555564963009247,16071952869409677613,16427931000609391906,4544940297070559153,7002524724779691507,7058690387090136591,3320804507114463109,6980331214411470310,11686273001582636539,2162929253110530528,1289024027014075876,12912348027364970622,29670725839237940,18050146197947385173,13440843739444226983,9621189639203823792,3312146226260008784,36034654501003202,8469117396476169128,13438750451163865823,12744953094505275568,10533338986816089591,16091417403324713917,17633521234326237490,9005]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_3 : List (List Nat) := [[w4,w90,w3,w2,w1,w0,w7],[w4,w2,w1,w16,w0,w12,w5],[w10,w4,w2,w1,w0,w12,w5],[w4,w2,w1,w0,w12,w13,w5],[w4,w2,w1,w0,w12,w7],[w4,w2,w1,w0,w12,w9,w5],[w14,w4,w2,w1,w0,w12,w5],[w4,w3,w2,w33,w1,w0,w5],[w4,w3,w2,w1,w26,w0,w5],[w4,w3,w2,w29,w1,w0,w5],[w8,w4,w3,w2,w1,w16,w0,w5],[w8,w10,w4,w3,w2,w1,w0,w5],[w8,w4,w3,w2,w1,w0,w13,w5],[w8,w4,w3,w2,w1,w0,w7],[w8,w4,w3,w2,w1,w0,w9,w5],[w8,w14,w4,w3,w2,w1,w0,w5],[w8,w4,w87,w2,w1,w0,w5],[w8,w4,w2,w33,w1,w0,w5],[w8,w4,w2,w1,w26,w0,w5],[w8,w4,w2,w29,w1,w0,w5],[w8,w4,w2,w1,w0,w5,w165],[w8,w4,w2,w1,w16,w0,w5],[w8,w10,w4,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w13,w5],[w8,w4,w2,w1,w0,w5,w7],[w8,w4,w2,w1,w0,w7],[w8,w20,w4,w2,w1,w0],[w8,w4,w2,w1,w0,w9,w5],[w8,w14,w4,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w5,w40],[w36,w8,w4,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w5,w63],[w360,w4,w3,w2,w1,w16,w0,w5],[w4,w361,w3,w2,w1,w16,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_3 : LevelN true s25_T 7 s25_d_7_3 := levelStep_fast (nl := 694) (nx := s25_x_6) (decHints s25_P 1095 [5022679252112202562,17705805154352411483,13092877960704938541,12102116899134763184,17955597929325671135,2036521969105055562,17668429487303570143,12744966873612837677,2238543915534454264,17297794293635867134,18269130100083487533,16076973234724916675,13965611633685414962,1080102069749362173,13842940252040261888,734895001036652785,17884602618588377823,9620183309433750317,12745075954695598095,16437633160201102393,16365549514367623617,3872588666487305652,3314385378516066078,3311763173676462852,14704257383488807700,3314474365790059713,3665679563418091683,3311345152444723653,7218689676863004500,7218689853809152720,3691875468073685052,1406299508689788732,16110552283361702431,9822460935758006322,8133219658733056909,17294383538523016688,17359354070074156077,6149964246510114209,2259152572302841163,12983308465900049754,15289143200382389835,3167206954250723099,7584331843000498311,5886738255182344041,12974682788899346517,17389206790725774833,3831984619114145069,7590288996999760000,9607633231654006633,8382007551737549493,1109343403664138027,3312972620450235739,17661804178082311029,10749517805063079213,3099934460149101237,12983308534631192709,2907161588328323191,16139622009128989252,863340263228027474,13025523048429838091,3329765391197227828,12914726000431969275,9621146230439882225,6367336566914998091,1264764399339777528,17667046698710405397,4745627502105412625,7124495625436902577,4834756978220596657,2188277587810377524,1882316929171240267,13067688960182825435,17358199399562751476,16111115261798479405,3313632138811538018,14684884370886680534,7124446483308322131,1661639212524560223,18068968599216566747,11974496027221624621,8277395310610931531,9801647942584366420,16093038421190888240,1594086661281505122,17634901932558365147,9740721269678765869,6589575113920312031,14352395644112504837,5525691571040514783,17635168925178216771,14685102786856871725,16092350493207069407,17700885917984485490,12671754623061399597,17632299385638057981,16084656578477369389,6354004290502329474,3311471062291983861,15842275698609938199,7506920098077617649,18351953787713192671,13380445948268727108,17632922412809465332,37582407205611053,986810718518971663,757413201825498288,17835062906723205855,12818313038049364013,503702629180063676,9812768217378276404,9430322925906643763,3872167658136583358,3311354298018761904,3976115185549376310,18143871721234685947,5354574023114199775,6623937531446510943,3310960131690155188,4120219384119446424,14684929063902286559,8731905443392557791,18064183426585346531,16408634322080188205,12989740286885115062,14524917528497669604,9584465342929251826,18190285027138404485,10583260157861414669,18127796964277744826,16084938111244552493,3310674493196732562,733520161127194601,8277481447240163275,12816078028758527478,17295150241727262196,1004306890725845293,10583258111218343895,17711341425432649481,12955520501604629037,3732133109898198196,14653784487455935235,6182258639113724639,3800115195264308289,12912887812115848963,12912887979915308860,1460297142063903548,11736182490463515668,4369300654892133882,6724358146506220291]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_4 : List (List Nat) := [[w10,w4,w3,w1,w16,w0,w5],[w4,w3,w2,w41,w1,w16,w0,w5],[w14,w4,w3,w2,w1,w16,w0,w5],[w36,w4,w3,w2,w1,w16,w0,w5],[w4,w3,w2,w1,w362,w16,w0,w5],[w4,w3,w2,w1,w0,w73,w5],[w80,w4,w3,w2,w1,w16,w0,w5],[w80,w4,w3,w2,w1,w0,w5],[w363,w4,w3,w2,w1,w16,w0,w5],[w4,w3,w2,w1,w16,w0,w5,w63],[w129,w4,w3,w2,w1,w16,w0,w5],[w10,w4,w177,w3,w2,w1,w0,w5],[w10,w4,w178,w3,w2,w1,w0,w5],[w10,w4,w3,w2,w1,w0,w48,w5],[w4,w3,w2,w1,w0,w48,w5],[w61,w4,w3,w2,w1,w0,w5],[w10,w4,w3,w2,w179,w1,w0,w5],[w10,w4,w3,w2,w1,w0,w5,w364],[w10,w22,w4,w3,w1,w0,w5],[w10,w4,w3,w1,w0,w5,w7],[w10,w4,w3,w1,w0,w7],[w10,w4,w3,w2,w1,w0,w9,w5],[w25,w10,w4,w3,w2,w1,w0,w5],[w10,w4,w3,w2,w1,w0,w5,w40],[w10,w4,w3,w2,w1,w0,w5,w63],[w129,w10,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w13,w365,w5],[w366,w4,w3,w2,w1,w0,w13,w5],[w4,w367,w3,w2,w1,w0,w13,w5],[w368,w4,w3,w2,w1,w0,w13,w5],[w4,w3,w2,w1,w0,w13,w9,w5],[w4,w3,w2,w1,w13,w9,w5],[w14,w4,w3,w2,w1,w0,w13,w5],[w25,w4,w3,w2,w1,w13,w5],[w4,w3,w2,w53,w1,w0,w13,w5],[w4,w3,w2,w53,w1,w0,w5],[w4,w3,w2,w1,w0,w13,w73,w5],[w61,w4,w3,w2,w1,w0,w13,w5],[w59,w4,w3,w2,w1,w0,w13,w5],[w59,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w13,w5,w40],[w36,w4,w3,w2,w1,w0,w13,w5],[w4,w3,w2,w1,w0,w13,w5,w63],[w4,w3,w2,w1,w0,w13,w5,w369],[w370,w4,w3,w2,w1,w0,w13,w5],[w65,w3,w2,w1,w0,w5],[w4,w88,w2,w1,w0,w5],[w4,w3,w2,w1,w28,w0,w5],[w4,w3,w2,w28,w0,w5],[w4,w3,w39,w2,w1,w0,w5],[w4,w3,w39,w2,w0,w5],[w22,w4,w3,w2,w1,w9,w5],[w22,w4,w3,w2,w1,w0,w5,w40],[w36,w22,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w41,w1,w0,w5,w7],[w4,w3,w2,w1,w0,w9,w5,w7],[w14,w4,w3,w2,w1,w0,w5,w7],[w25,w4,w3,w2,w1,w0,w5,w7],[w4,w3,w2,w19,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_4 : LevelN true s25_T 7 s25_d_7_4 := levelStep_fast (nl := 694) (nx := s25_x_6) (decHints s25_P 1047 [17596372250242552295,16094768973701654573,4448406540111306146,849788346289847739,12804542421703273978,7595751712724466617,7747745210296513247,13165907041981262619,12803938944248689073,6441996509544226992,12803864613296502152,17497011660685773729,12804837326066770733,12732717242807704737,12889158910521242032,8876014439496363509,3123399371155222714,7758345321313394620,14640630346953009963,7052614124266435295,17812545120033906175,13230219369667455021,3111424061300502966,3110587694999890795,800565345711604447,13525072228167096843,16111339642311586018,12877905555979367633,482644629460204475,4336403314351726379,14558777826594107831,3111417506433036725,13108214567366237083,3310965643015729585,17027086180362459996,14900090440092752810,15919248513960953799,1971710549602135260,11212815578709122075,14179518318072790135,3311490942811110861,5502465004846140635,1215827710839276255,17699001728532477898,9006669246412848235,3314021263061515356,10605411708046400753,14042184709329015519,5520337772696948168,5502479750306382559,14898716654052360927,17925083444726855109,14538428610847923245,15479385251264671230,16112519378216234495,8193681256610507458,16101991353185667883,15194910971784004818,840404553751844566,16090676235006578524,3529083639062501586,1105665268710179064,16114774429768059888,13631816273711532674,13606182946774038299,7772419072594020022,18243504566943296363,16072834640615225088,3106206897127944674,7712258094825075383,3310905182782489552,1005959539208687438,7939281899763730411,18117815461858732331,3135960373220703517,8899921774300439263,4461675196703821936,11541449804532624189,3110787972672916235,3151142524307559135,1975723636499341133,3310909924864633755,9824996868912782333,837800379851145333,8083390486483302923,10095883089511374619,837157106244066062,18150314643558686475,3310340194417757741,3312128901007739886,17362185422014298639,16594933026892151565,9236304371101636251,1098325319996012815,2178494231014772978,3310725297659425248,2184773726370979615,8356727990948666955,16109646350715515872,2182889401367810240,17348111084638482912,16144294109914283821,10850964922219367921,5989535834891481094,12804216089981487192,3310628098644079030,16076587278782917419,12734668703702038002,16082901555004616881,13897860422533247424,1005393909950558641,13271857473179934492,224928311303598566,3601314955954499390,644823347776678763,17500850652345953054,124960457213473209,3162650979328420126,4768738262909289728,195625601589510187,13527453874897188608,933053275467135787,3174460210003520256,3122980252241034815,16149551110980301535,13898077611141096435,16983848194618356402,8133328246811868673,16069049266956100343,17487481610113649906,7741129120332917773,1170356250805972992,16102457146211241579,16082422370454123011,12966671683517543427,8431828121428110833,2233986642430264287,17500716589224312314,11724544245848994594,18208121408050159371,13547917298116899002,2008673598109376374,12731886169934049466,4463261512396114849,16073696657623988993,8364274335542878739,15353860748692467898,18212323023761348241,17708399112837483533,1007252150450871309,49748163255020396,3132096010071184351,16080962335600033274,48560]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_5 : List (List Nat) := [[w21,w4,w3,w2,w1,w0,w5],[w30,w4,w3,w2,w1,w0,w5],[w125,w4,w3,w2,w1,w0,w7],[w4,w83,w3,w2,w1,w0,w7],[w4,w3,w2,w41,w1,w0,w7],[w4,w3,w2,w1,w0,w9,w7],[w14,w4,w3,w2,w1,w0,w7],[w25,w4,w3,w2,w1,w0,w7],[w4,w3,w2,w19,w1,w0,w7],[w21,w4,w3,w2,w1,w0,w7],[w4,w3,w2,w1,w38,w0,w7],[w30,w4,w3,w2,w1,w0,w7],[w20,w4,w3,w2,w41,w1,w0],[w20,w4,w3,w2,w1,w0,w9],[w14,w20,w4,w3,w2,w1,w0],[w25,w20,w4,w3,w2,w1,w0],[w3,w2,w1,w67,w0,w5],[w66,w4,w2,w1,w0,w5],[w4,w3,w2,w1,w102,w0,w5],[w14,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w41,w1,w9,w5],[w4,w3,w2,w41,w1,w0,w5,w40],[w109,w4,w3,w2,w1,w0,w9,w5],[w4,w110,w3,w2,w1,w0,w9,w5],[w4,w3,w23,w1,w0,w9,w5],[w11,w4,w3,w2,w1,w0,w9,w5],[w11,w4,w3,w2,w1,w0,w5],[w11,w4,w3,w1,w0,w9,w5],[w11,w4,w3,w1,w0,w5],[w14,w4,w3,w2,w1,w0,w9,w5],[w14,w4,w3,w2,w1,w9,w5],[w36,w4,w3,w2,w1,w0,w9,w5],[w4,w3,w2,w1,w0,w9,w5,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_5 : LevelN true s25_T 7 s25_d_7_5 := levelStep_fast (nl := 694) (nx := s25_x_6) (decHints s25_P 1103 [1993583593901102697,13403195262004932791,13797918690216998768,1004787330403012093,11244909590338527116,1242414864947677979,12058534883338619675,13405820995564678010,17005151812679595888,661450118661797791,6980311120347115743,8838106684923622833,10056887581344522123,10027460445423145951,13897872252434778914,1432139467992083962,12047327997442925611,15077488310758669178,18100870424976154459,13550754083269984179,12829613211870872287,6596407525686244792,3540919318192960270,4416972668689406811,795830417553579004,8002433859229721567,3665801628614467071,2191915685892402685,8554424174829486815,16963742847463579499,10113785406445265887,16121622493753761627,4465921423629481507,4463261552826321842,13257247081908187858,17777436020805696443,936506688386359869,13011708440248766943,2584884839634485739,4463405740098534902,6596422420472902179,4467489136640219938,10127561187681220419,795830078245919607,12406846060141884383,12696737357951209100,17442969075020106533,3311266402200051648,10583445028072513472,1005651047389547637,16121811295409332076,16101281218223455664,2584797369442090531,17884883796626718199,3745632288814895933,11244919455404128251,4466220489866152823,16093877942343392210,15000923912163619601,17767508688974062303,15865614976192257037,3737849418284314847,17706097708399541746,17706358829965558589,3868786209670760733,13093040804765610843,3313735490048441845,12881909845735221228,17707929296527291824,6565697792458330941,8838308994413541554,18240668125093569503,17969093523886773309,16131082367977593117,1006434528554512881,12745181508025901051,18162466832887713279,4463858617047566909,4255897443028156964,17524700163003595535,15511591129447869616,4890781844094336371,16982720936953307845,8376121653358997178,3311217418892652671,8554339462992313481,17961445497951926123,14466347345923298365,11605513433440451506,140508923753890290,13421816768326515639,17401646112719966454,3223376224888823681,15121447851495408607,2098048771753689761,8138782102317895458,14317725571830596575,3202325222673994706,17495151803248708748,13046804004343897101,16149453856795742450,3121262001717837763,136845062808904415,16069474564427480094,2162262339447934400,10850983234402246443,17502542362736198374,17491630068122595152,1005726850794983251,18348473210606260020,279136254814841869,16118663170688695803,17491774103510451011,601318539480129712,10439078116927386288,6043675355984969210,10838370659139547136,11541318962842654853,12686282994211228427,16076472983050206722,16076446251179963171,3667124104863940947,10544016537256149983,18353386599577678262,4464848299198272829,6698742398557568117,16076474064209629663,10583217429175251795,13227317413103877626,7722316502135124406,13524839365097757547,17415905003904496049,12712256277261034813,3310628120266009458,4463544103929634781,6043766094903369538,7742164627661350557,6043675354042118144,13405821863732492974,15122846715835572982,4818688526176409279,1975702610282884595,11199235311311565535,7733311667049556843,4464951489850223723,7196595759018663712,1084837506117418481,17600875782202307002,13749966538283141421,1953214503074249137,6214388806379102124,17826337632405578719,17144524549401839165,17500737236448732127,16139544240147837368,7196688699063974755,11599811818111254013,12806565039124910061,9005829124123598321,2592401694404770319,17085280261018143247,16124344572282138011,11235785074509725074,4463554046801993499,777347521928960775,3311908102296434479,17370102302351801321,13339102116084393789,739680376857878962,16077084576174944688,17568173509450789328,1970111469238299917,43134984378]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_6 : List (List Nat) := [[w4,w3,w2,w1,w0,w45,w9],[w17,w4,w3,w2,w1,w0,w9,w5],[w17,w4,w3,w2,w1,w0,w9],[w17,w4,w3,w2,w1,w0],[w14,w4,w371,w3,w2,w1,w0,w5],[w14,w4,w372,w3,w2,w1,w0,w5],[w14,w4,w3,w2,w62,w1,w0,w5],[w4,w3,w2,w62,w1,w0,w5],[w4,w3,w2,w1,w0,w9,w5],[w14,w4,w3,w2,w1,w0,w5,w373],[w14,w25,w4,w3,w2,w1,w5],[w14,w4,w3,w2,w1,w0,w5,w40],[w14,w4,w3,w2,w1,w0,w5,w63],[w58,w3,w2,w1,w0,w5],[w4,w60,w2,w1,w0,w5],[w4,w3,w2,w128,w1,w0,w5],[w36,w25,w4,w3,w2,w1,w0,w5],[w105,w4,w3,w2,w1,w0,w5],[w123,w4,w3,w2,w1,w0,w5],[w4,w54,w2,w1,w0,w5],[w4,w3,w2,w106,w1,w0,w5],[w4,w3,w2,w1,w0,w57,w5],[w89,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w107,w1,w0,w5],[w108,w4,w3,w2,w1,w0,w5],[w126,w3,w2,w1,w0,w5],[w4,w127,w2,w1,w0,w5],[w4,w3,w2,w176,w1,w0,w5],[w4,w3,w2,w1,w374,w0,w5],[w4,w3,w2,w375,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_6 : LevelN true s25_T 7 s25_d_7_6 := levelStep_fast (nl := 694) (nx := s25_x_6) (decHints s25_P 860 [17568175026236269023,16076615032103565613,14895220219998761186,6043579030236426681,13078698626119496124,3245718653035934177,6214398298982675423,10898139849854487531,18022257553349178335,17415910913816349213,16071708760227140925,3310628152978552915,13059860261719236382,7367310360906242843,1956600672198987547,14895902863235456523,16964192500652564147,11664224073450199835,17565945165642596021,13957146739254017821,15361206870127436019,3310622599620436703,1108156867904760845,6383336917466739126,16101128133435186987,11664157462742872947,17961164028468141558,3151160447158921773,557162132462035679,8349568915071545783,9583775906751004147,8194048216671153029,12684026279156980587,800246184016551426,1530643518546164235,3737753829794214879,795916727622057456,16615639291254403770,18005094302990536178,15119675339382128941,12804455980663442937,2395336460541439473,4890659782512554975,125946716659457548,10439235170389320990,18001978932700756435,6365976985677435405,3255523851182858030,4845296040799171040,2165461622786855135,10511431252495677199,1953187884585453206,10111493706891627520,12734499075868702604,8349418888534944672,6441995445676667695,9502322167391499656,11592470700571373042,1966434755301978591,17014048950236466971,4465134886338497516,795741443533758264,2270362532946423994,12804209893764115952,3766214331286700208,6089956677806843166,10439337536520315733,1007648391352414904,3112885313740201865,13106345994922259423,17689973763190820656,9956887789734036864,1007929864753974027,16071789783916874525,1084817343545999074,18352370858262051496,10853321848181975837,16093679812923487174,8720059448866395779,13740684240125616863,16194575582994932402,9824996874200526512,12282074510558015669,1090145990694543607,16072236503473528306,3311503481999588002,1090137057198661391,12330278260294717618,17850630629356832252,49750430254073917,804832882114732202,17823142406372719627,11577066551095564349,1089232422179027456,8349422045733989879,10561545746417496254,1004832959041266402,15194930797920575293,16293462847111962118,3701485980289646149,6570176609338144824,12912348434894475487,29670725839237936,3180889379244877,2164824445547885279,13449853137722223437,10849172279097872608,1997643234298843142,16076628278921359799,1011932357184240515,7595780233104171018,13242902835357910272,11529513062793867954,49733153082550784]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7 : List (List Nat) := ((s25_d_7_0 ++ (s25_d_7_1 ++ s25_d_7_2)) ++ ((s25_d_7_3 ++ s25_d_7_4) ++ (s25_d_7_5 ++ s25_d_7_6)))
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := (LevelN_append (LevelN_append s25_l_7_0 (LevelN_append s25_l_7_1 s25_l_7_2)) (LevelN_append (LevelN_append s25_l_7_3 s25_l_7_4) (LevelN_append s25_l_7_5 s25_l_7_6)))
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_7 : 264 = s25_d_7.length := by decide +kernel
def s25_d_8_0 : List (List Nat) := [[w4,w3,w2,w49,w1,w0,w5],[w4,w3,w2,w1,w24,w0,w5],[w32,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w6,w5],[w3,w2,w1,w0,w6,w5],[w15,w3,w2,w1,w0,w5],[w68,w4,w3,w2,w1,w0,w5],[w42,w4,w3,w2,w1,w0,w5],[w4,w31,w3,w2,w1,w0,w5],[w27,w4,w3,w2,w1,w0,w5],[w4,w90,w3,w2,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_0 : LevelN true s25_T 8 s25_d_8_0 := levelStep_fast (nl := 264) (nx := s25_x_7) (decHints s25_P 746 [3357039319761981849,1734193793108233878,17779782077716045662,17754885617805059586,2517846043310319282,7968625404154148687,1263507423127759254,1968621563858248065,18315971899058560795,284328412623875921,2001834302968009250,3037235392653844962,9333743322211953198,8531687922563805537,3035538777912535449,16817260591056525870,17406178561701682708,2952724474701491106,17490942099475107618,11065794610052063956,6815803958172752278,18005718523008608662,17560064366555029988,8503840147447429960,2778477355481855590,16607294107388473378,3072548520002226418,16074396197197915682,1157811165705739760,1369621048340116063,2158266967546663446,2159022679936004176,16078900220135338608,2157318758067014145,10549109552871073488,17735489733332103833,16788268377081590045,10307664325067543017,17446958193262719183,6782467189300666905,1592049414395459945,7450763656572658591,11716560417431265126,1197417543714317026,16179737461939339054,1576855814051066401,2158725186005315097,2158725407572317506,1362517985855886690,8668899253109527015,11510764039754503912,1577291181990057465,1006802106567954713,12834684398175838703,6638832883371373909,4505110949828112469,13102620168413720197,15704962980739675602,6791321774055404339,9912951864481108369,6379477880286836101,3331028017453588309,9574958437144363402,2198750949933614366,18140973996468583612,10600896496922293021,3581398661925303091,10489379540555632990,17895138952098211857,6157922499447584181,9800991628611231221,9168912807342520888,16151067125368495610,424215789005304625]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8_1 : List (List Nat) := [[w4,w2,w1,w0,w12,w5],[w8,w4,w3,w2,w1,w0,w5],[w8,w4,w2,w1,w0,w5],[w4,w3,w2,w1,w16,w0,w5],[w10,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w13,w5],[w22,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w5,w7],[w4,w3,w2,w1,w0,w7],[w20,w4,w3,w2,w1,w0],[w4,w3,w2,w41,w1,w0,w5],[w4,w3,w2,w1,w0,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_1 : LevelN true s25_T 8 s25_d_8_1 := levelStep_fast (nl := 264) (nx := s25_x_7) (decHints s25_P 956 [13970481058767304673,14573372069334228465,6846372324253493249,10042888506528776957,6365999570790285795,6318362635806355287,11737404860721651541,6363044624647514136,6379446214794434696,13717766038429906408,14119682358016772852,17392392321938424627,16092687183081977117,3880681796734506321,1386859298301276657,12903956931070393935,337892085208967924,959793613212948211,3682804779180290239,16686676473885688511,7041867407202302929,6866014529375828251,13655190969412811732,17857249416887302159,16107076906430842397,16933076395124838721,16680641486959153021,12952262868450363123,2014219231194470129,8049654328234541135,13024140860790342071,18402235138509349296,13361444205834611584,17821150405266570578,2157912374100748102,13808793385127848759,7925611516566614199,15183565220151721503,11494302068699559158,18242708245445068504,17631589397741875631,9213748968547135370,8608474416918327159,13182794667310739935,17072068304966369067,68415929504889967,18387969619111506703,17514385656300977968,3528279066198208521,15208459339334950393,17812263196520554100,31414122004410368,1106688690183307743,8074843141063003520,14699026821358776446,17906839798080802239,16072486495926513659,8607746745280289921,12723196321336405232,6920073628446432752,9224789925919101407,16172553332241467400,9159764816192675313,11529227183771293680,17431060291002694431,2251239679920910257,14551665999848874235,17442228095022725663,2158041854178811809,11241436528211831,2162307663009882352,2486019927616418274,2963976767857142434,11793417893232975474,16081923480768166563,2663011054662875249,13405996350831392463,16081804483963697824,52531066588274849,2858125629414444555,17453966454635263011,2356092827872169832,3593658781284868575,4413461619820748601,8700724076747137503,17699673519966300702,795881620494051869,16071952520476991967,2193783389671041953,16365643588951733218,11309523132904447477,1108446326858621407,278676801189794046,13117025288282113545,14848154677963330546,2277121700656898303,122123877618287878,4468338503668855480,16070820528477577212,3115712430731625137,14111081512228344288,795481324545652735,6337324302013079552,15910323429448940587,5700180322458346236,666477426174672652,15450475902368070093,3284798507373616828,18257360904514551455,13266293548812124149,13164817494671109457,13823500774873870774,8696978056322942652,2159953069544468251,14946263117996351403,9154076327632575990,17419557084746645252,16069775637115509724,13448243129784926401,17344419754195939505,169561117]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8_2 : List (List Nat) := [[w14,w4,w3,w2,w1,w0,w5],[w25,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w5,w40],[w36,w4,w3,w2,w1,w0,w5],[w4,w3,w2,w1,w0,w5,w63],[w129,w4,w3,w2,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_2 : LevelN true s25_T 8 s25_d_8_2 := levelStep_fast (nl := 264) (nx := s25_x_7) (decHints s25_P 505 [13379458603356649771,3122896557343018322,1509471967940189687,13969942802423875515,17344119431120265913,5741282461231012368,17306117067383749335,9366027253790891781,10201249060622503853,17595437311903894827,10160675811108220842,13763769826074934059,13504639382803123133,3816377376147632399,1093099218798386672,16095874968373710593,612495087951548097,1494266615386120,49717581965029383,2278049503003146752,1953227400093352692,2108231993945623887,2015910656338038668,8139147044834250523,7998564400581100559,2129231717121916942,1953730740649593807,2482604768195885183,18006273746197946018,14952851826391556918,14924071338467504563,824363971311717619,17416966965677831950,12685354411877866359,2358377476667408608,3509293155297603113,13101498031226016223,15122818171493052640,7348716396928360630,2207639002412917282,15050795883484364587,840586474119217393,12297218608902355626,2511033743036443147,18006273746197946018,16105773330998403883,17349821593405878992,13450576061914996524,17329039860892044144,2157419840163220509,11537846014227385229,2173780526407163982,15122859091757753241,1970379897636619,2210935222794310111,16402706474541507232,2158861255326999305,11664577150753759222,16864606910226800826,698881]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8 : List (List Nat) := (s25_d_8_0 ++ (s25_d_8_1 ++ s25_d_8_2))
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := (LevelN_append s25_l_8_0 (LevelN_append s25_l_8_1 s25_l_8_2))
def s25_x_8 := toC16 s25_d_8
theorem s25_n_8 : 29 = s25_d_8.length := rfl
def s25_d_9 : List (List Nat) := [[w4,w3,w2,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_9 : LevelN true s25_T 9 s25_d_9 := levelStep_fast (nl := 29) (nx := s25_x_8) (decHints s25_P 66 [17943178167543470473,8426850153380641124,2273525666031315241,9241161031983443852,15562126901407875978,3745446226317469687,14193719790048375183,180937928912207]) s25_cfg s25_l_8 s25_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 10 := lowSearch s25_B s25_l_9 (by decide +kernel)

def T_raw : Nat := 17294089677398080238
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s25_T) (V := 12) (p0 := 2) (p1 := 10) (p2 := 11) (p3 := 43) (by decide +kernel) (by decide +kernel) s25_B (by change LowN true s25_R s25_T 10; exact s25_L) h hlt

end PEqualNP.Outside.L_lib_25202

theorem PEqualNP.Outside.L_lib_25202 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294089677398080238 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_25202.lower 11 h
  omega

import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130033__k12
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
def w2 : Nat := 18446462603027742720
def w3 : Nat := 14757395258967641292
def w4 : Nat := 17361641481138401520
def w5 : Nat := 6148820867675914240
def w6 : Nat := 5787213827046133840
def w7 : Nat := 14757170082422194176
def w8 : Nat := 67555025218437360
def w9 : Nat := 57421771435671756
def w10 : Nat := 18397485201154441040
def w11 : Nat := 18432387754677305088
def w12 : Nat := 12297641735351828480
def w13 : Nat := 18446650250148948650
def w14 : Nat := 71776119077928960
def w15 : Nat := 18422818335611355050
def w16 : Nat := 18389041707765399552
def w17 : Nat := 12320347724212513530
def w18 : Nat := 57420895262343168
def w19 : Nat := 22518341739479120
def w20 : Nat := 18446742978492890880
def w21 : Nat := 47851476196393130
def w22 : Nat := 18085043209519168250
def w23 : Nat := 3689292520605548544
def w24 : Nat := 187647121205930
def w25 : Nat := 18432388630850633676
def w26 : Nat := 18442521884633399280
def w27 : Nat := 14757394382794312704
def w28 : Nat := 17316604797659443280
def w29 : Nat := 18432107379212156928
def w30 : Nat := 6147507294877799760
def w31 : Nat := 6124988953138320640
def w32 : Nat := 18374686483949813760
def w33 : Nat := 18398892232440938240
def w34 : Nat := 11574427654092267680
def w35 : Nat := 225176545447116
def w36 : Nat := 70369817935872250
def w37 : Nat := 18389322083230547712
def w38 : Nat := 9838263505978427528
def w39 : Nat := 14757320200119158920
def w40 : Nat := 5787390436101386480
def w41 : Nat := 264913582878960
def w42 : Nat := 17361464872083148880
def w43 : Nat := 14757245141270676548
def w44 : Nat := 18446550907555369040
def w45 : Nat := 2459715994191571626
def w46 : Nat := 12659337080509235200
def w47 : Nat := 17216886076613765802
def w48 : Nat := 12321754755499010730
def w49 : Nat := 18422537230001766400
def w50 : Nat := 4919131752989213764
def w51 : Nat := 17361376567555522560
def w52 : Nat := 12297922840961417130
def w53 : Nat := 6196671613727866880
def w54 : Nat := 18422817605466914560
def w55 : Nat := 71776849222369450
def w56 : Nat := 23925373025976320
def w57 : Nat := 6148914326164296960
def w58 : Nat := 18398611856975790080
def w59 : Nat := 18374967589559402410
def w60 : Nat := 12249977906276641280
def w61 : Nat := 280375465148160
def w62 : Nat := 18389229354886605482
def w63 : Nat := 12320160077091307600
def w64 : Nat := 9857404096456984780
def w65 : Nat := 57646071807790284
def w66 : Nat := 11596945995831746800
def w67 : Nat := 67818908009165040
def w68 : Nat := 12610271374108307200
def w69 : Nat := 3675217672255110912
def w70 : Nat := 14757240726044295232
def w71 : Nat := 15046614663075745872
def w72 : Nat := 17294086455919964160
def w73 : Nat := 14699973487531969536
def w74 : Nat := 12297828652328593920
def w75 : Nat := 18446463333172183210
def w76 : Nat := 8102099357864587376
def w77 : Nat := 14757183328101338124
def w78 : Nat := 12249978636421081770
def w79 : Nat := 281105609588650
def w80 : Nat := 18420003542893920160
def w81 : Nat := 18374967735588290508
def w82 : Nat := 18413248040372076424
def w83 : Nat := 18374967890207113200
def w84 : Nat := 18084855562397962320
def w85 : Nat := 3689480167726754474
def w86 : Nat := 18427322304606961664
def w87 : Nat := 12320347380615129770
def w88 : Nat := 12250071364765024000
def w89 : Nat := 6149008514797120170
def w90 : Nat := 8608349214746279936
def w91 : Nat := 12316969972951591662
def w92 : Nat := 6872211557990727680
def w93 : Nat := 12297917687000660730
def w94 : Nat := 876173328588
def w95 : Nat := 12297904441321516782
def w96 : Nat := 18374967203012345680
def w97 : Nat := 18413247456256524032
def w98 : Nat := 45036683478958240
def w99 : Nat := 18378908608601456640
def w100 : Nat := 18446649520004508160
def w101 : Nat := 12297642465496268970
def w102 : Nat := 54044020174749888
def w103 : Nat := 5787125522518507520
def w104 : Nat := 4919056694140731392
def w105 : Nat := 9856278179370010824
def w106 : Nat := 14355223815585792
def w107 : Nat := 18445336677350834170
def w108 : Nat := 54308109123907824
def w109 : Nat := 19140590478557252
def w110 : Nat := 67553994426286080
def w111 : Nat := 18446639212082995360
def w112 : Nat := 12321567108377804800
def w113 : Nat := 18446463479201071308
def w114 : Nat := 12297679264776069666
def w115 : Nat := 6187101464517476352
def w116 : Nat := 12252792698994076170
def w117 : Nat := 18422724877122972330
def w118 : Nat := 6148821211273298000
def w119 : Nat := 18446612720724707464
def w120 : Nat := 18432388338792857480
def w121 : Nat := 12297652773417781770
def w122 : Nat := 13889101254044418048
def w123 : Nat := 15914683491453522000
def w124 : Nat := 18062524867779689130
def w125 : Nat := 4629771061636907072
def w126 : Nat := 18397204482091909120
def w127 : Nat := 3746713415867891712
def w128 : Nat := 6144129251559101696
def w129 : Nat := 18397485888349208560
def w130 : Nat := 88304527626320
def w131 : Nat := 14757170958595522764
def w132 : Nat := 9838113388281462784
def w133 : Nat := 5832250510525092080
def w134 : Nat := 38281180957114504
def w135 : Nat := 18446462895085518916
def w136 : Nat := 4957337290982293504
def w137 : Nat := 5787125866115891280
def w138 : Nat := 12252793386188843690
def w139 : Nat := 1030792151280
def w140 : Nat := 6196672343872307370
def w141 : Nat := 280719062531920
def w142 : Nat := 57421187320119364
def w143 : Nat := 12288258503118203392
def w144 : Nat := 12297922110816976640
def w145 : Nat := 67554338023669840
def w146 : Nat := 13527405908887011328
def w147 : Nat := 3472540227093983472
def w148 : Nat := 18084954904991541930
def w149 : Nat := 10127624197330734220
def w150 : Nat := 12259548201515919906
def w151 : Nat := 4957412933946328268
def w152 : Nat := 18446743708637331370
def w153 : Nat := 47850746051952640
def w154 : Nat := 17361377598347673840
def w155 : Nat := 18446463633819894000
def w156 : Nat := 15982242639840564480
def w157 : Nat := 6124895494649937920
def w158 : Nat := 14699974363705298124
def w159 : Nat := 17207315197258934784
def w160 : Nat := 18397292786619535440
def w161 : Nat := 5787406241581039440
def w162 : Nat := 3689348595698578176
def w163 : Nat := 17339123139398922400
def w164 : Nat := 17364456273855836410
def w165 : Nat := 922126094231669964
def w166 : Nat := 3526372316402430192
def w167 : Nat := 9857253686702243840
def w168 : Nat := 8589208916325498880
def w169 : Nat := 22606302669721680
def w170 : Nat := 12320435685142756090
def w171 : Nat := 5764695485306654720
def w172 : Nat := 18423944604885647360
def w173 : Nat := 49258120935833600
def w174 : Nat := 14699749187159851008
def w175 : Nat := 12316969680893815466
def w176 : Nat := 18441958634032136106
def w177 : Nat := 1152640029898506240
def w178 : Nat := 17197820544983690922
def w179 : Nat := 31525678435270768
def w180 : Nat := 57420946801950732
def w181 : Nat := 18424224980350795520
def w182 : Nat := 57421479377895560
def w183 : Nat := 18389228770771053090
def w184 : Nat := 57608834441325294
def w185 : Nat := 18446743322090274640
def w186 : Nat := 18446649666033396258
def w187 : Nat := 9857403804399208584
def w188 : Nat := 14757319616003606528
def w189 : Nat := 22782911724974320
def w190 : Nat := 22519028934246640
def w191 : Nat := 12320160764286075120
def w192 : Nat := 14757432788391882478
def w193 : Nat := 17361652519204354810
def w194 : Nat := 67741985144875770
def w195 : Nat := 5787389748906618960
def w196 : Nat := 66991774617174186
def w197 : Nat := 9570879354831018
def w198 : Nat := 12297642422546596000
def w199 : Nat := 11574515958619894000
def w200 : Nat := 14757170374479970372
def w201 : Nat := 9838338564826909900
def w202 : Nat := 72056494543077120
def w203 : Nat := 6172840429334713770
def w204 : Nat := 18085032171453214960
def w205 : Nat := 3689330050029789730
def w206 : Nat := 5832249823330324560
def w207 : Nat := 18432388029555212096
def w208 : Nat := 18433513998181793616
def w209 : Nat := 18216198479838769152
def w210 : Nat := 922112023918804992
def w211 : Nat := 15875430926332779600
def w212 : Nat := 1175457438800810064
def w213 : Nat := 18394107449893519172
def w214 : Nat := 6125176600259526570
def w215 : Nat := 12320159733493923840
def w216 : Nat := 14738254668489084040
def w217 : Nat := 6125175870115086080
def w218 : Nat := 18446462946625126480
def w219 : Nat := 18432294880304474760
def w220 : Nat := 6147694899049332720
def w221 : Nat := 18427509951728167594
def w222 : Nat := 18374873400926579200
def w223 : Nat := 18374874131071019690
def w224 : Nat := 12259548785631472298
def w225 : Nat := 18442520853841248000
def w226 : Nat := 17294087486712115440
def w227 : Nat := 6148821743849242828
def w228 : Nat := 12297923184558800890
def w229 : Nat := 8590334816232603648
def w230 : Nat := 17207408655747317504
def w231 : Nat := 6158391016886304768
def w232 : Nat := 18037197230880915280
def w233 : Nat := 12315932085514337018
def w234 : Nat := 6193857551154872480
def w235 : Nat := 18037191733322775120
def w236 : Nat := 5787401474167339770
def w237 : Nat := 71776462675312720
def w238 : Nat := 6148821159733690436
def w239 : Nat := 12297829674530810606
def w240 : Nat := 14757170357300101184
def w241 : Nat := 18374878898484719360
def w242 : Nat := 8575134067975061248
def w243 : Nat := 14757450457887342336
def w244 : Nat := 14757357729543400106
def w245 : Nat := 5823242624073486416
def w246 : Nat := 18384537738769792938
def w247 : Nat := 18401426606743552000
def w248 : Nat := 6193856863960104960
def w249 : Nat := 18446537661876225092
def w250 : Nat := 56295854348697800
def w251 : Nat := 14757170907055915200
def w252 : Nat := 14757324615345540236
def w253 : Nat := 4669178159680995532
def w254 : Nat := 6148909172203540560
def w255 : Nat := 14757394966909865096
def w256 : Nat := 14757170666537746568
def w257 : Nat := 15986934255957377024
def w258 : Nat := 17316605484854210800
def w259 : Nat := 730144440490
def w260 : Nat := 54044226333180144
def w261 : Nat := 8102240645108789488
def w262 : Nat := 13902613083721826544
def w263 : Nat := 5823243173829300432
def w264 : Nat := 5787214514240901360
def w265 : Nat := 723578337436019370
def w266 : Nat := 57421170140250176
def w267 : Nat := 58547138766831696
def w268 : Nat := 9869789184413698296
def w269 : Nat := 12315844055864617706
def w270 : Nat := 57685860384829692
def w271 : Nat := 18379470802640764752
def w272 : Nat := 14757381188654776320
def w273 : Nat := 18414373356163628800
def w274 : Nat := 57421496557764748
def w275 : Nat := 14757394657672219712
def w276 : Nat := 9857254562875572428
def w277 : Nat := 9857478863247690956
def w278 : Nat := 14757244849212900352
def w279 : Nat := 18407144410806702160
def w280 : Nat := 4629700418014806016
def w281 : Nat := 31526228191084784
def w282 : Nat := 17352633594686795856
def w283 : Nat := 67642986148679920
def w284 : Nat := 2464219937417374458
def w285 : Nat := 18443349816889307376
def w286 : Nat := 2464069544842502706
def w287 : Nat := 11597033956761989360
def w288 : Nat := 15010726603536781392
def w289 : Nat := 17316428875798958160
def w290 : Nat := 18392419407486713856
def w291 : Nat := 18394107157835742976
def w292 : Nat := 14757311369666396288
def w293 : Nat := 18397484857557057280
def w294 : Nat := 1157513409031327824
def w295 : Nat := 18446726485818470400
def w296 : Nat := 10127469664407388160
def w297 : Nat := 39407098044088460
def w298 : Nat := 18446556061516125440
def w299 : Nat := 18446686903399861248
def w300 : Nat := 38468243962768042
def w301 : Nat := 187990718589690
def w302 : Nat := 2497847057451721386
def w303 : Nat := 48038393173158570
def w304 : Nat := 768438411859724970
def w305 : Nat := 5787355114290335952
def w306 : Nat := 13511829677408496
def w307 : Nat := 12297922454414360400
def w308 : Nat := 6158391747030745258
def w309 : Nat := 70644695842880250
def w310 : Nat := 8589302374813881600
def w311 : Nat := 12297642319467380872
def w312 : Nat := 12297828798357482018
def w313 : Nat := 14467884449918369856
def w314 : Nat := 18102703041302608
def w315 : Nat := 17325436075055796304
def w316 : Nat := 13889189558572044368
def w317 : Nat := 9856127786795139072
def w318 : Nat := 14757244866392769540
def w319 : Nat := 18446463290222510240
def w320 : Nat := 18446649562954181130
def w321 : Nat := 18279312096555248
def w322 : Nat := 4629965331597684976
def w323 : Nat := 5835065303242526970
def w324 : Nat := 56570947004070650
def w325 : Nat := 17307597460963651632
def w326 : Nat := 16927529800487840426
def w327 : Nat := 14467963923993233544
def w328 : Nat := 13816762185012936704
def w329 : Nat := 10145638870722317516
def w330 : Nat := 5826620925090222300
def w331 : Nat := 14717988160923552832
def w332 : Nat := 12297730039879454800
def w333 : Nat := 12659529495044140800
def w334 : Nat := 5836471947981967440
def w335 : Nat := 12288071586141437952
def w336 : Nat := 6144035793070718976
def w337 : Nat := 3689572896070696704
def w338 : Nat := 3684788551609941930
def w339 : Nat := 17361376911152906320
def w340 : Nat := 1130122031756410880
def w341 : Nat := 14766740961777025194
def w342 : Nat := 6147413492792033280
def w343 : Nat := 93802085766480
def w344 : Nat := 8608536861867485866
def w345 : Nat := 3526583422635012336
def w346 : Nat := 57421917464559854
def w347 : Nat := 67555068168110330
def w348 : Nat := 18432388046735081284
def w349 : Nat := 18442521197438631760
def w350 : Nat := 17216960843404471978
def w351 : Nat := 17325612134355234928
def w352 : Nat := 14703351238792891404
def w353 : Nat := 14770681912099602672
def w354 : Nat := 17348129651460993024
def w355 : Nat := 9856315777513728762
def w356 : Nat := 9856277904492103816
def w357 : Nat := 14757394434333920268
def w358 : Nat := 4957412349830775876
def w359 : Nat := 75058848482372
def w360 : Nat := 11574251045037015040
def w361 : Nat := 18374779942438196480
def w362 : Nat := 17216961135462248174
def w363 : Nat := 723401728380766730
def w364 : Nat := 12667692269370650368
def w365 : Nat := 57702215620296668
def w366 : Nat := 12272589706504503120
def w367 : Nat := 3697736013994590032
def w368 : Nat := 18392981601526021968
def w369 : Nat := 12307492260027367168
def w370 : Nat := 18397766676131217232
def w371 : Nat := 12319784731309288176
def w372 : Nat := 18431261854770200320
def w373 : Nat := 18432669229654081280
def w374 : Nat := 18432388304433119104
def w375 : Nat := 15625327215327596624
def w376 : Nat := 18390167607672504320
def w377 : Nat := 10145484062921064448
def w378 : Nat := 14757240451166388224
def w379 : Nat := 15910179548227719168
def w380 : Nat := 18389129737415118864
def w381 : Nat := 57509801085391068
def w382 : Nat := 18446462877905649728
def w383 : Nat := 18428448204514066432
def w384 : Nat := 4669106914763472896
def w385 : Nat := 14757324014050118656
def w386 : Nat := 17279378288871780096
def w387 : Nat := 14757258386949820496
def w388 : Nat := 18432195615020306496
def w389 : Nat := 17221957393609436928
def w390 : Nat := 8286903691756240640
def w391 : Nat := 15875276994704855120
def w392 : Nat := 1175527807545004112
def w393 : Nat := 8309422033495719760
def w394 : Nat := 4634204361240608848
def w395 : Nat := 4669177558385573952
def w396 : Nat := 13893605197270220880
def w397 : Nat := 14757381463532683328
def w398 : Nat := 12315844124584094458
def w399 : Nat := 6147783272296435792
def w400 : Nat := 15982430656328957952
def w401 : Nat := 17352457672826310736
def w402 : Nat := 15983368883345053008
def w403 : Nat := 15010585866048393296
def w404 : Nat := 8093232758657183824
def w405 : Nat := 14757245124090807360
def w406 : Nat := 15046755400564133968
def w407 : Nat := 18397485750910255056
def w408 : Nat := 9869639616472547568
def w409 : Nat := 2518263132958403322
def w410 : Nat := 12315843780986710698
def w411 : Nat := 12261800585445681834
def w412 : Nat := 17072196900484849824
def w413 : Nat := 2315026818062655648
def w414 : Nat := 70369087791431760
def w415 : Nat := 1073741824250
def w416 : Nat := 18062513142518968320
def w417 : Nat := 384213343299502080
def w418 : Nat := 18062249259728240640
def w419 : Nat := 6148908828606156800
def w420 : Nat := 18392981532806545216
def w421 : Nat := 18446533246649843776
def w422 : Nat := 154532923346060
def w423 : Nat := 18446550563957985280
def w424 : Nat := 12681855078651330560
def w425 : Nat := 18014673391583296
def w426 : Nat := 5769199153654550544
def w427 : Nat := 14757170683717615756
def w428 : Nat := 12272496248016120400
def w429 : Nat := 18446655017562648320
def w430 : Nat := 5836383643454341120
def w431 : Nat := 3689310181511073808
def w432 : Nat := 4629925594560253132
def w433 : Nat := 6149101243141062400
def w434 : Nat := 4957338167155622092
def w435 : Nat := 5787368359969479900
def w436 : Nat := 6148895634466620416
def w437 : Nat := 18398798773952555520
def w438 : Nat := 18446726829415854160
def w439 : Nat := 14757394674852088900
def w440 : Nat := 17361640793943634000
def w441 : Nat := 70369774986199280
def w442 : Nat := 3746751529407685290
def w443 : Nat := 18389322813374988202
def w444 : Nat := 18389322229259435810
def w445 : Nat := 67730947078922480
def w446 : Nat := 57571305017084108
def w447 : Nat := 18432201129758315844
def w448 : Nat := 18442334280461866320
def w449 : Nat := 5832162549594849520
def w450 : Nat := 1248904471955963904
def w451 : Nat := 18441865175543753386
def w452 : Nat := 9757796331596458
def w453 : Nat := 16204128072107073696
def w454 : Nat := 17506330657267317498
def w455 : Nat := 3038428546443422378
def w456 : Nat := 15948653659115814912
def w457 : Nat := 17197745778192984746
def w458 : Nat := 2497996591033133738
def w459 : Nat := 13522901939891404714
def w460 : Nat := 9847684267636293802
def w461 : Nat := 18446556405113509200
def w462 : Nat := 12299049110235709440
def w463 : Nat := 2459566460610159274
def w464 : Nat := 13546733854428998314
def w465 : Nat := 18429010054955990784
def w466 : Nat := 5796221713497739504
def w467 : Nat := 54043195541028864
def w468 : Nat := 14703126886881165312
def w469 : Nat := 57701270727491328
def w470 : Nat := 17678035916428738560
def w471 : Nat := 38281326986002602
def w472 : Nat := 8574984534393648896
def w473 : Nat := 18408182006186180608
def w474 : Nat := 150117696964744
def w475 : Nat := 176609055252640
def w476 : Nat := 1239334322745573376
def w477 : Nat := 3490342969619263600
def w478 : Nat := 14719114078010526788
def w479 : Nat := 4919281870686178508
def w480 : Nat := 17361553176610775200
def w481 : Nat := 12316782033772609536
def w482 : Nat := 12261800035689867818
def w483 : Nat := 18446463427661463744
def w484 : Nat := 17361640450346250240
def w485 : Nat := 12297829726070418170
def w486 : Nat := 18424132252006853290
def w487 : Nat := 18374702976624234240
def w488 : Nat := 18085048707077308410
def w489 : Nat := 922125269597948940
def w490 : Nat := 17506321826814554866
def w491 : Nat := 12731870419501494448
def w492 : Nat := 17072280789786094828
def w493 : Nat := 3038287259199220266
def w494 : Nat := 12153149036796881064
def w495 : Nat := 3617008641903833650
def w496 : Nat := 2459565876494606882
def w497 : Nat := 3472328296227680304
def w498 : Nat := 57701614324875088
def w499 : Nat := 18431262129648107328
def w500 : Nat := 12310776844857682512
def w501 : Nat := 12315744438393131088
def w502 : Nat := 18429010398553374544
def w503 : Nat := 8590522463353809578
def w504 : Nat := 9856401530830780664
def w505 : Nat := 9856403738443971322
def w506 : Nat := 56383883998417112
def w507 : Nat := 9856128061673046080
def w508 : Nat := 2464032015418261520
def w509 : Nat := 12320346994068073040
def w510 : Nat := 12320248038021550160
def w511 : Nat := 18389042437909840042
def w512 : Nat := 8589396563446704810
def w513 : Nat := 9856128817587290352
def w514 : Nat := 12297735537437594960
def w515 : Nat := 6158578664007510698
def w516 : Nat := 18443360854955260666
def w517 : Nat := 54131500068655184
def w518 : Nat := 6167961166096695296
def w519 : Nat := 56482986073828090
def w520 : Nat := 6126303213131202640
def w521 : Nat := 18392982288720789488
def w522 : Nat := 22793949790927610
def w523 : Nat := 18397485931298881530
def w524 : Nat := 22519071883919610
def w525 : Nat := 5825495008003248344
def w526 : Nat := 14481888628876902650
def w527 : Nat := 56294995355238400
def w528 : Nat := 14074822580633850
def w529 : Nat := 14757394399974181892
def w530 : Nat := 18062337220658483200
def w531 : Nat := 6147694211854565200
def w532 : Nat := 18379470527762857744
def w533 : Nat := 22798717204627280
def w534 : Nat := 22705988860685050
def w535 : Nat := 13777355688264269824
def w536 : Nat := 13777548102799175424
def w537 : Nat := 12659425385036861520
def w538 : Nat := 4668052242594021576
def w539 : Nat := 18407336825341607760
def w540 : Nat := 18014742111060048
def w541 : Nat := 5533811289099078668
def w542 : Nat := 17724749741687502330
def w543 : Nat := 11551909312352788560
def w544 : Nat := 6195358771074192890
def w545 : Nat := 11596769386776494160
def w546 : Nat := 6147694941999005690
def w547 : Nat := 18432107671269933124
def w548 : Nat := 22799404399394800
def w549 : Nat := 22799447349067770
def w550 : Nat := 24206478635564970
def w551 : Nat := 6147501797319659600
def w552 : Nat := 18432107963327709320
def w553 : Nat := 15982392757537529224
def w554 : Nat := 12307398801538984448
def w555 : Nat := 4669318897169383628
def w556 : Nat := 15875466797899644144
def w557 : Nat := 18397469395674788080
def w558 : Nat := 57608542383549098
def w559 : Nat := 3746901062989097642
def w560 : Nat := 18432294296188922368
def w561 : Nat := 57421625406783658
def w562 : Nat := 18432388484821745578
def w563 : Nat := 13902753821210214640
def w564 : Nat := 18216207860047345800
def w565 : Nat := 18432295026333362858
def w566 : Nat := 57495954110825540
def w567 : Nat := 12273996737791000320
def w568 : Nat := 12307399385654536840
def w569 : Nat := 5796397635358224624
def w570 : Nat := 12278688791994477158
def w571 : Nat := 18437172829282500352
def w572 : Nat := 18389042583938728140
def w573 : Nat := 5787389886345572464
def w574 : Nat := 5787214376801947856
def w575 : Nat := 7378772688332303018
def w576 : Nat := 18378344559136276224
def w577 : Nat := 16932033743713643258
def w578 : Nat := 14757171113214345456
def w579 : Nat := 13889102284836569328
def w580 : Nat := 17325611996916281424
def w581 : Nat := 9857441333823449770
def w582 : Nat := 14757320217299028108
def w583 : Nat := 6147507982072567280
def w584 : Nat := 6192543291161990480
def w585 : Nat := 14757170632178008192
def w586 : Nat := 12275311040733555290
def w587 : Nat := 14757319650363344904
def w588 : Nat := 18378909639393607920
def w589 : Nat := 18398892576038322000
def w590 : Nat := 18431262438885752712
def w591 : Nat := 57645195634461696
def w592 : Nat := 14411298908615424
def w593 : Nat := 8102028989120393328
def w594 : Nat := 14635599280733952
def w595 : Nat := 12273904009447058090
def w596 : Nat := 12307399531683424938
def w597 : Nat := 15982149181352181760
def w598 : Nat := 18406492537850232688
def w599 : Nat := 18412967080791375872
def w600 : Nat := 33495522236366848
def w601 : Nat := 9291067801709084912
def w602 : Nat := 71776703193481352
def w603 : Nat := 17361500193894199408
def w604 : Nat := 18374967443530514312
def w605 : Nat := 18408462381651328768
def w606 : Nat := 18413117198488340616
def w607 : Nat := 8608480056630015744
def w608 : Nat := 9838394347862163336
def w609 : Nat := 9871759028214794376
def w610 : Nat := 18393826782370594816
def w611 : Nat := 71776411135705156
def w612 : Nat := 18374967151472738116
def w613 : Nat := 18427602680072109824
def w614 : Nat := 18419722480234004480
def w615 : Nat := 26740122793738240
def w616 : Nat := 9280934547926319308
def w617 : Nat := 18420002855699152640
def w618 : Nat := 71776806272696480
def w619 : Nat := 14757253971723439180
def w620 : Nat := 18374967546609729440
def w621 : Nat := 18401706982208700160
def w622 : Nat := 18419899089289257120
def w623 : Nat := 6872316011595390720
def w624 : Nat := 11574532107696930720
def w625 : Nat := 11601167776886005920
def w626 : Nat := 70368744194048000
def w627 : Nat := 18084768331612160250
def w628 : Nat := 13489125312045449216
def w629 : Nat := 3689329904000901632
def w630 : Nat := 9800057967985347788
def w631 : Nat := 5832161518802698240
def w632 : Nat := 11529479962335703280
def w633 : Nat := 12250053549240676044
def w634 : Nat := 13489312229022214656
def w635 : Nat := 12250066897999035120
def w636 : Nat := 18422630688490149120
def w637 : Nat := 3708432819026329600
def w638 : Nat := 18422818627669131246
def w639 : Nat := 18422593451123684130
def w640 : Nat := 1107604033614315520
def w641 : Nat := 18422818679208738810
def w642 : Nat := 18422553765625859850
def w643 : Nat := 18445320141726740720
def w644 : Nat := 48076068626287854
def w645 : Nat := 48115702584504570
def w646 : Nat := 2464313421675560960
def w647 : Nat := 6125139362893061580
def w648 : Nat := 6125165905790957040
def w649 : Nat := 12610095452247822080
def w650 : Nat := 18445336634401161200
def w651 : Nat := 11596770073971261680
def w652 : Nat := 17197782431443897344
def w653 : Nat := 3675068138673698560
def w654 : Nat := 1152651755159227050
def w655 : Nat := 71963766199134890
def w656 : Nat := 57496538226377932
def w657 : Nat := 14355369844473890
def w658 : Nat := 18432388776879521774
def w659 : Nat := 18442521927583072250
def w660 : Nat := 14700011601071763114
def w661 : Nat := 17294098181180684970
def w662 : Nat := 18413248332429852620
def w663 : Nat := 18420003886491303920
def w664 : Nat := 15948877959487933440
def w665 : Nat := 17678299799219466240
def w666 : Nat := 17197558131071778816
def w667 : Nat := 13473286821273844474
def w668 : Nat := 18446463187143295112
def w669 : Nat := 11592442327483850976
def w670 : Nat := 187939178982126
def w671 : Nat := 17361377392189243584
def w672 : Nat := 47851768254169326
def w673 : Nat := 18422817751495802658
def w674 : Nat := 6124989245196096836
def w675 : Nat := 67766131451019504
def w676 : Nat := 18427603410216550314
def w677 : Nat := 17524350579108937728
def w678 : Nat := 12682042725772536490
def w679 : Nat := 4955161099772380356
def w680 : Nat := 12297828695278266890
def w681 : Nat := 45223643405396650
def w682 : Nat := 54268372086475980
def w683 : Nat := 70369474338488490
def w684 : Nat := 18377782339327164330
def w685 : Nat := 6147506951280416000
def w686 : Nat := 47851819793776890
def w687 : Nat := 18422817648416587530
def w688 : Nat := 18432387806216912652
def w689 : Nat := 6124989296735704400
def w690 : Nat := 57632877668253900
def w691 : Nat := 18445331179792694010
def w692 : Nat := 9838338272769133704
def w693 : Nat := 4919056986198507588
def w694 : Nat := 11574515615022510240
def w695 : Nat := 18085032214402887930
def w696 : Nat := 18084955248588925690
def w697 : Nat := 2464350951099802146
def w698 : Nat := 17197820837041467118
def w699 : Nat := 18062525211377072890
def w700 : Nat := 6845575888801652480
def w701 : Nat := 18374742559042843392
def w702 : Nat := 18446744069414584320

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
def s0_d_2 : List (List Nat) := [[w38,w362,w4],[w1,w3,w490],[w1,w491,w3],[w1,w492,w4],[w493,w3,w4],[w494,w3,w4],[w495,w1,w4],[w363,w6,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w38,w1,w3,w4],[w1,w3,w362,w4],[w496,w1,w3,w4],[w34,w1,w3,w4],[w1,w3,w4,w22],[w363,w1,w3,w4],[w497,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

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
def s2_d_2 : List (List Nat) := [[w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 9849522676848167088
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [16,32,128,2048,32768]
def s3_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[2,0,1,3]]
def s3_d_3 : List (List Nat) := [[w38,w3,w4,w0],[w8,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 4 [12816]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 12606893622847385332
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (14757395258967641292,5,[2,3,0],true) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(14757395258967641292,5,[2,3,0],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,5,6,7,9,10,11,13,15],[0,1,3,8,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,16,32,64,128,512,1024,2048,8192,32768]
def s4_QM : List Nat := [1,2,8,256,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [45024]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 550010496986777506
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,32,128,256,512,1024]
def s5_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [45024]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 12163282290579646668
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s6_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 9852337469565601978
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,128,2048,32768]
def s7_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 646839366466537722
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,2048]
def s8_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12306273760625339080
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12306366703717646160
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (13889313184910721216,5,[3,4,0],true) := mkSlice (w := 6) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (71777214294589695,5,[1,4,2,0],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (67555025218437360,3,[0,4,1],true) := mkSlice (w := 4) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (3472328296227680304,3,[4,0,3],true) := mkSlice (w := 4) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (57421771435671756,3,[4,2,0],false) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (17361641481138401520,6,[4,1,3,0],true) := mkSlice (w := 4) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_11 : SliceProp true s10_R s10_T (3689348814741910323,4,[3,0,2,4],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_12 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_13 : SliceProp true s10_R s10_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(13889313184910721216,5,[3,4,0],true),(71777214294589695,5,[1,4,2,0],false),(67555025218437360,3,[0,4,1],true),(3472328296227680304,3,[4,0,3],true),(17361376567555522560,3,[0,1,3],false),(4919131752989213764,3,[2,3,4],false),(868082074056920076,3,[0,3,4],false),(57421771435671756,3,[4,2,0],false),(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,6,[4,1,3,0],true),(1085102592571150095,4,[0,3,1,4],false),(3689348814741910323,4,[3,0,2,4],false),(6148914691236517205,4,[2,1,3,4],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_13
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,2)]),(0,[]),(1,[(2,2,3)]),(1,[(0,0,1)]),(2,[]),(0,[(1,0,1)]),(3,[]),(0,[(3,0,2)]),(4,[]),(5,[]),(0,[(3,0,1),(1,3,2)]),(6,[]),(7,[]),(8,[(1,0,2),(2,4,3)]),(0,[(1,0,2),(0,3,1)]),(9,[(2,0,2),(3,4,3)]),(0,[(0,1,2),(1,3,0)]),(9,[]),(0,[(1,1,2),(2,3,0)]),(8,[]),(0,[(0,0,1)]),(0,[(2,0,2)]),(10,[]),(11,[]),(9,[(2,0,3)]),(12,[]),(8,[(1,0,2),(0,4,3)]),(1,[]),(13,[]),(8,[(3,0,3)]),(8,[(1,0,3)]),(8,[(1,0,2)]),(9,[(2,0,2),(1,4,3)]),(9,[(3,2,3)]),(9,[(1,2,3)]),(0,[(1,0,2)]),(9,[(2,0,2)]),(9,[(0,0,3)]),(0,[(3,1,2)]),(8,[(1,2,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(8,[(3,2,3)]),(0,[(3,0,1)]),(0,[(0,0,2),(3,3,1)]),(0,[(0,0,2)]),(0,[(2,0,1),(1,3,2)]),(0,[(2,0,1)]),(0,[(0,0,2),(1,3,1)]),(0,[(2,0,1),(3,3,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,6,8,10,11,12,13,14,15,19,22,23,25,27,29,31],[0,1,2,3,5,7,16,17,18,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,64,256,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s10_QM : List Nat := [1,2,4,8,32,128,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 50 50 32767 16 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,27,25,23,22,19,17,9,28,4,8,12,6,11,2,3],[0,29,24,5,7,30,37,42,34,33,39,31,36,20,21,112],[52,51,1225,64,61,65,68,114,50,63,67,113,127,193,70,53],[26,32,1174,57,35,949,43,386,1760,78,187,59,60,66,69,73],[58,85,62,71,118,119,120,86,197,389,1297,72,107,138,188,40],[41,106,110,111,115,125,129,143,186,402,55,117,121,123,130,145],[349,1137,56,74,81,108,109,124,128,139,189,196,287,79,80,83],[87,92,94,95,99,122,126,131,151,163,192,201,216,290,318,38],[915,76,77,105,116,144,148,190,203,220,263,294,297,305,311,313],[324,337,408,577,1179,75,96,102,104,134,174,191,194,198,200,202],[204,214,217,218,233,257,265,268,289,312,317,322,325,327,360,375],[376,388,418,498,1306,82,88,89,93,97,10,103,136,137,146,155],[157,161,169,175,184,195,199,209,215,222,223,230,259,260,266,269],[270,280,295,301,319,323,326,328,336,338,341,357,14,371,398,417],[419,429,431,459,464,588,589,859,1176,1178,1233,1447,1495,1550,54,90],[132,149,152,156,158,159,167,170,176,177,178,213,231,248,258,261],[262,264,267,271,272,273,278,279,281,282,284]]
def s10_d_2 : List (List Nat) := [[w12,w16,w10],[w18,w5,w10],[w19,w5,w11],[w17,w11,w13],[w6,w5,w364],[w266,w5,w10],[w5,w167,w10],[w168,w12,w10],[w9,w227,w10],[w365,w12,w10],[w9,w307,w10],[w1,w62,w10],[w5,w366,w7],[w367,w5,w7],[w74,w16,w10],[w498,w1,w10],[w18,w228,w10],[w19,w5,w207],[w63,w499,w2],[w229,w63,w0],[w63,w0,w16],[w63,w11,w2],[w19,w5,w230],[w500,w11,w2],[w19,w231,w11],[w68,w84,w16],[w501,w0,w16],[w12,w16,w368],[w169,w5,w11],[w6,w5,w369],[w18,w5,w232],[w17,w11,w75],[w12,w16,w370],[w17,w0,w62],[w233,w0,w62],[w1,w62,w502],[w170,w11,w13],[w8,w308,w11],[w371,w11,w13],[w8,w234,w11],[w69,w85,w17],[w17,w372,w13],[w503,w17,w0],[w17,w373,w13],[w18,w5,w208],[w267,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 46 = s10_d_2.length := rfl
def s10_d_3_0 : List (List Nat) := [[w179,w1,w11,w2],[w8,w1,w11,w119],[w8,w90,w1,w11],[w38,w91,w10,w2],[w504,w1,w0,w2],[w268,w1,w11,w2],[w1,w3,w10,w86],[w9,w12,w10,w2],[w9,w5,w10,w2],[w5,w7,w0,w10],[w14,w5,w3,w10],[w18,w1,w10,w2],[w1,w16,w10,w2],[w63,w3,w0,w2],[w19,w5,w7,w0],[w19,w1,w11,w2],[w6,w5,w70,w0],[w6,w12,w0,w16],[w18,w6,w5,w0],[w6,w5,w0,w11],[w6,w5,w27,w0],[w5,w4,w80,w11],[w8,w5,w7,w80],[w5,w7,w28,w0],[w234,w7,w4,w0],[w8,w1,w11,w111],[w8,w1,w374,w2],[w8,w92,w1,w11],[w5,w7,w71,w0],[w8,w5,w34,w11],[w140,w7,w22,w0],[w5,w22,w15,w11],[w36,w5,w7,w15],[w5,w7,w235,w0],[w505,w1,w0,w2],[w17,w7,w0,w13],[w1,w17,w11,w2],[w31,w22,w11,w13],[w36,w1,w156,w2],[w236,w1,w0,w16],[w1,w22,w0,w62],[w506,w1,w0,w2],[w36,w1,w11,w13],[w36,w1,w120,w2],[w1,w84,w0,w16],[w5,w7,w375,w0],[w36,w5,w1,w11],[w78,w22,w0,w16],[w309,w1,w11,w2],[w48,w22,w11,w2],[w36,w1,w376,w20],[w12,w4,w16,w10],[w18,w5,w4,w10],[w8,w5,w7,w10],[w9,w269,w10,w2],[w270,w1,w10,w2],[w180,w1,w10,w2],[w9,w93,w10,w2],[w9,w121,w10,w2],[w105,w1,w10,w2],[w19,w5,w4,w11],[w8,w1,w207,w2],[w5,w122,w123,w0],[w5,w7,w4,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_0 : LevelN true s10_T 3 s10_d_3_0 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 13 [7844246204872289500,395645361756]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_1 : List (List Nat) := [[w6,w5,w72,w11],[w8,w6,w5,w11],[w6,w5,w209,w0],[w210,w6,w5,w0],[w6,w5,w272,w0],[w6,w124,w11,w2],[w6,w17,w11,w2],[w125,w5,w123,w0],[w6,w5,w3,w273],[w6,w5,w377,w0],[w6,w5,w378,w0],[w6,w5,w379,w0],[w171,w6,w5,w11],[w6,w1,w364,w2],[w5,w3,w10,w172],[w19,w5,w7,w10],[w9,w5,w10,w44],[w5,w70,w0,w10],[w237,w5,w3,w10],[w1,w16,w10,w44],[w266,w1,w10,w2],[w1,w380,w10,w2],[w274,w1,w10,w2],[w381,w1,w10,w2],[w5,w3,w10,w181],[w9,w5,w46,w10],[w1,w46,w16,w10],[w6,w12,w16,w10],[w6,w307,w3,w0],[w18,w6,w5,w10],[w6,w5,w275,w0],[w9,w1,w10,w382],[w9,w1,w10,w383],[w5,w7,w10,w15],[w5,w3,w10,w49],[w23,w1,w10,w49],[w167,w1,w10,w2],[w168,w1,w10,w2],[w64,w12,w10,w2],[w5,w64,w10,w2],[w5,w112,w3,w10],[w31,w5,w7,w10],[w310,w1,w10,w2],[w5,w3,w10,w54],[w9,w5,w12,w10],[w12,w1,w16,w10],[w276,w12,w10,w2],[w12,w3,w16,w10],[w12,w0,w16,w10],[w18,w12,w10,w2],[w9,w12,w10,w113],[w9,w12,w16,w10],[w12,w16,w10,w2],[w12,w16,w10],[w9,w12,w126,w10],[w141,w9,w12,w10],[w12,w37,w10,w2],[w23,w12,w32,w10],[w65,w12,w10,w2],[w307,w3,w0,w10],[w18,w1,w10,w13],[w182,w1,w10,w2],[w1,w183,w10,w2],[w142,w1,w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_1 : LevelN true s10_T 3 s10_d_3_1 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 26 [13902364917068926556,8284609933280604669,68978808687725838,30570894060273935]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_2 : List (List Nat) := [[w184,w1,w10,w2],[w24,w1,w16,w10],[w18,w5,w1,w10],[w5,w277,w10,w2],[w5,w366,w3,w2],[w157,w5,w7,w10],[w56,w5,w7,w10],[w127,w5,w3,w10],[w5,w73,w7,w10],[w14,w5,w10,w25],[w5,w0,w10,w29],[w18,w5,w3,w10],[w9,w5,w7,w10],[w35,w9,w5,w10],[w18,w5,w0,w10],[w9,w5,w10,w20],[w9,w14,w5,w10],[w18,w9,w5,w10],[w18,w5,w10,w2],[w18,w5,w10],[w94,w9,w5,w10],[w5,w16,w10,w2],[w9,w5,w10,w185],[w173,w9,w5,w10],[w5,w7,w32,w10],[w14,w5,w7,w10],[w5,w174,w7,w10],[w5,w0,w10,w11],[w18,w5,w7,w10],[w5,w3,w81,w10],[w5,w37,w10,w2],[w14,w23,w5,w10],[w65,w5,w10,w2],[w5,w27,w0,w10],[w18,w14,w5,w10],[w106,w14,w5,w10],[w5,w158,w3,w10],[w5,w275,w0,w10],[w127,w1,w7,w10],[w14,w1,w10,w29],[w1,w7,w16,w10],[w9,w95,w10,w2],[w9,w114,w10,w2],[w1,w16,w10,w20],[w14,w1,w16,w10],[w9,w74,w10,w2],[w9,w57,w10,w2],[w134,w91,w10,w2],[w9,w1,w10,w135],[w9,w1,w10,w86],[w9,w1,w10,w186],[w9,w115,w1,w10],[w18,w1,w16,w10],[w18,w1,w126,w10],[w141,w18,w1,w10],[w9,w311,w10,w2],[w9,w238,w10,w2],[w9,w239,w10,w2],[w9,w312,w10,w2],[w1,w16,w10,w185],[w173,w1,w16,w10],[w365,w1,w10,w2],[w9,w228,w10,w2],[w367,w1,w7,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_2 : LevelN true s10_T 3 s10_d_3_2 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 29 [8140027013725396188,1148970743591038572,17435095269686437569,70589479989841036,967183]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_3 : List (List Nat) := [[w228,w7,w0,w10],[w187,w1,w10,w2],[w14,w228,w3,w10],[w6,w5,w240,w0],[w19,w5,w70,w0],[w19,w1,w207,w2],[w19,w6,w5,w11],[w19,w17,w11,w2],[w19,w5,w240,w0],[w507,w63,w0,w2],[w508,w63,w0,w2],[w63,w0,w25,w2],[w9,w63,w0,w2],[w63,w7,w0,w2],[w23,w63,w0,w2],[w19,w12,w0,w16],[w19,w12,w11,w2],[w19,w1,w11,w13],[w19,w5,w1,w11],[w19,w5,w7,w33],[w19,w5,w88,w7],[w19,w5,w25,w20],[w19,w5,w0,w29],[w19,w18,w5,w0],[w19,w5,w3,w11],[w19,w5,w11,w2],[w19,w5,w7,w11],[w19,w5,w0,w11],[w19,w5,w11],[w19,w69,w5,w7],[w19,w5,w27,w0],[w19,w143,w11,w2],[w19,w128,w11,w2],[w509,w3,w0,w2],[w9,w68,w84,w2],[w6,w12,w68,w16],[w384,w6,w5,w0],[w6,w5,w385,w0],[w18,w6,w5,w68],[w6,w5,w386,w0],[w6,w5,w387,w0],[w6,w5,w0,w388],[w266,w6,w5,w0],[w6,w5,w0,w207],[w5,w46,w3,w96],[w6,w5,w7,w96],[w6,w5,w7,w241],[w6,w5,w181,w25],[w136,w6,w5,w0],[w6,w5,w188,w0],[w6,w5,w159,w0],[w6,w5,w15,w11],[w6,w5,w167,w0],[w6,w168,w12,w0],[w6,w5,w278,w0],[w6,w5,w156,w0],[w6,w31,w5,w11],[w6,w5,w313,w0],[w6,w84,w0,w16],[w12,w84,w0,w16],[w6,w227,w3,w0],[w9,w6,w227,w0],[w12,w0,w16,w279],[w314,w12,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_3 : LevelN true s10_T 3 s10_d_3_3 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 40 [15208581239199035919,14183462571918328051,14251295523983028469,6892187686597412302,17712603593338256842,17748493692762361202,116]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_4 : List (List Nat) := [[w23,w6,w144,w0],[w510,w3,w0,w2],[w6,w1,w0,w62],[w6,w5,w7,w97],[w6,w5,w242,w7],[w169,w5,w7,w0],[w6,w157,w5,w11],[w18,w6,w5,w33],[w56,w6,w5,w11],[w9,w5,w232,w2],[w5,w7,w232,w0],[w14,w5,w3,w232],[w137,w5,w7,w0],[w18,w6,w5,w88],[w6,w5,w230,w0],[w5,w7,w211,w0],[w212,w5,w7,w0],[w9,w6,w5,w11],[w9,w6,w5,w81],[w18,w6,w5,w11],[w6,w5,w32,w11],[w14,w6,w5,w11],[w5,w7,w0,w160],[w161,w5,w7,w0],[w6,w5,w243,w0],[w280,w5,w123,w0],[w6,w5,w7,w271],[w6,w5,w7,w389],[w6,w5,w7,w273],[w6,w5,w390,w7],[w5,w7,w391,w0],[w392,w5,w7,w0],[w5,w393,w7,w0],[w394,w5,w7,w0],[w14,w6,w5,w37],[w162,w6,w144,w0],[w395,w6,w5,w0],[w6,w57,w0,w29],[w1,w16,w368,w2],[w6,w74,w0,w16],[w6,w231,w0,w11],[w169,w1,w11,w2],[w1,w37,w160,w2],[w5,w4,w15,w11],[w5,w230,w4,w15],[w5,w15,w11,w26],[w8,w5,w15,w11],[w5,w163,w4,w11],[w5,w15,w11,w107],[w19,w5,w15,w11],[w5,w396,w7,w0],[w30,w15,w11,w2],[w17,w15,w11,w2],[w231,w4,w15,w11],[w281,w1,w11,w2],[w189,w1,w11,w2],[w79,w23,w17,w0],[w140,w7,w164,w0],[w12,w28,w0,w16],[w5,w28,w0,w29],[w18,w5,w28,w0],[w5,w28,w0,w11],[w5,w397,w28,w0],[w5,w27,w28,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_4 : LevelN true s10_T 3 s10_d_3_4 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 22 [4543626189611068828,3426242054284325874,14424781512009699032,378573]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_5 : List (List Nat) := [[w1,w4,w0,w511],[w8,w1,w11,w75],[w17,w7,w0,w75],[w8,w1,w58,w11],[w30,w7,w0,w58],[w21,w12,w16,w26],[w21,w18,w5,w26],[w308,w7,w4,w0],[w5,w7,w282,w0],[w21,w8,w5,w11],[w21,w17,w11,w2],[w21,w398,w37,w2],[w512,w1,w4,w0],[w66,w1,w11,w13],[w5,w66,w1,w11],[w12,w42,w0,w16],[w1,w4,w0,w62],[w1,w37,w129,w2],[w190,w1,w11,w2],[w8,w5,w1,w11],[w12,w315,w0,w16],[w30,w12,w0,w16],[w399,w12,w0,w16],[w1,w191,w11,w2],[w513,w1,w0,w2],[w30,w514,w3,w0],[w17,w43,w0,w13],[w8,w5,w11,w13],[w55,w5,w4,w11],[w5,w316,w7,w0],[w17,w25,w13,w20],[w17,w0,w29,w13],[w8,w1,w11,w13],[w515,w4,w0,w29],[w1,w0,w62,w26],[w8,w1,w0,w62],[w1,w0,w62,w516],[w517,w1,w0,w62],[w18,w17,w0,w13],[w17,w3,w11,w13],[w17,w11,w2,w13],[w67,w1,w11,w13],[w85,w17,w0,w2],[w170,w7,w0,w13],[w17,w7,w11,w13],[w308,w4,w0,w11],[w8,w143,w11,w13],[w8,w128,w11,w13],[w17,w4,w11,w13],[w17,w0,w11,w13],[w8,w17,w11,w13],[w1,w17,w11,w13],[w17,w11,w13],[w8,w116,w11,w13],[w283,w1,w11,w13],[w8,w69,w85,w1],[w69,w17,w7,w13],[w85,w17,w7,w0],[w85,w17,w0,w13],[w317,w17,w0,w13],[w284,w17,w0,w13],[w8,w234,w7,w0],[w17,w244,w0,w2],[w17,w400,w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_5 : LevelN true s10_T 3 s10_d_3_5 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 34 [15649828852762605871,4543654457975883204,1099991934224895476,17642077174619947260,5473209785870192583,60794744061251807]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_6 : List (List Nat) := [[w17,w318,w0,w13],[w17,w27,w0,w13],[w63,w192,w0,w2],[w63,w43,w0,w2],[w1,w193,w0,w62],[w1,w42,w0,w62],[w145,w1,w11,w2],[w1,w0,w62,w285],[w108,w1,w0,w62],[w24,w17,w0,w16],[w24,w233,w0,w16],[w194,w1,w11,w2],[w24,w17,w11,w2],[w105,w63,w0,w2],[w286,w63,w0,w2],[w24,w229,w17,w0],[w5,w4,w117,w11],[w5,w287,w1,w11],[w5,w1,w369,w4],[w5,w48,w4,w11],[w8,w5,w1,w230],[w5,w7,w288,w0],[w5,w401,w0,w29],[w5,w175,w4,w11],[w18,w245,w5,w0],[w18,w30,w5,w0],[w67,w5,w1,w11],[w5,w7,w289,w0],[w195,w5,w7,w0],[w5,w47,w4,w97],[w196,w5,w4,w11],[w8,w5,w47,w11],[w196,w5,w7,w26],[w5,w71,w0,w11],[w18,w5,w71,w0],[w5,w7,w0,w208],[w267,w5,w7,w0],[w5,w4,w246,w11],[w8,w45,w5,w11],[w5,w7,w402,w0],[w5,w7,w403,w0],[w8,w5,w11,w176],[w5,w282,w0,w11],[w197,w8,w5,w11],[w5,w4,w124,w11],[w30,w5,w0,w11],[w98,w8,w5,w11],[w5,w1,w17,w11],[w19,w8,w5,w11],[w245,w5,w7,w0],[w5,w404,w7,w0],[w30,w5,w405,w0],[w30,w5,w27,w0],[w5,w27,w406,w0],[w108,w1,w11,w2],[w9,w1,w208,w2],[w9,w1,w407,w2],[w518,w1,w4,w0],[w18,w1,w208,w2],[w519,w1,w0,w2],[w1,w16,w370,w2],[w8,w1,w290,w11],[w408,w1,w11,w2],[w17,w47,w11,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_6 : LevelN true s10_T 3 s10_d_3_6 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 32 [17748479371008597837,17743954885018076429,14357196277046701360,16735222246091783894,17709522072987522034,81428339]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_7 : List (List Nat) := [[w267,w1,w11,w2],[w409,w1,w11,w2],[w45,w17,w11,w2],[w8,w410,w11,w2],[w8,w411,w11,w2],[w8,w231,w1,w11],[w1,w371,w11,w2],[w17,w11,w176,w2],[w197,w17,w11,w2],[w87,w4,w11,w2],[w41,w1,w99,w11],[w8,w1,w11,w319],[w8,w1,w247,w11],[w8,w1,w11,w320],[w8,w248,w1,w11],[w8,w87,w11,w2],[w8,w138,w11,w2],[w8,w198,w11,w2],[w8,w118,w11,w2],[w139,w1,w99,w11],[w1,w170,w11,w2],[w1,w17,w372,w2],[w1,w17,w373,w2],[w520,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_7 : LevelN true s10_T 3 s10_d_3_7 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 9 [3404997843368597567,237474393604345]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3 : List (List Nat) := (((s10_d_3_0 ++ s10_d_3_1) ++ (s10_d_3_2 ++ s10_d_3_3)) ++ ((s10_d_3_4 ++ s10_d_3_5) ++ (s10_d_3_6 ++ s10_d_3_7)))
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := (LevelN_append (LevelN_append (LevelN_append s10_l_3_0 s10_l_3_1) (LevelN_append s10_l_3_2 s10_l_3_3)) (LevelN_append (LevelN_append s10_l_3_4 s10_l_3_5) (LevelN_append s10_l_3_6 s10_l_3_7)))
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 472 = s10_d_3.length := by decide +kernel
def s10_d_4_0 : List (List Nat) := [[w179,w9,w1,w0,w2],[w179,w1,w7,w0,w2],[w76,w1,w7,w0,w13],[w5,w76,w1,w7,w0],[w76,w1,w0,w16,w2],[w76,w1,w0,w11,w2],[w76,w52,w3,w0,w2],[w1,w3,w10,w82,w2],[w9,w6,w1,w82,w2],[w9,w8,w1,w82,w2],[w179,w9,w1,w82,w2],[w1,w4,w0,w82,w86],[w1,w4,w82,w11,w2],[w1,w4,w0,w120,w2],[w8,w1,w3,w97,w2],[w281,w1,w3,w97,w2],[w6,w1,w7,w0,w119],[w6,w1,w39,w0,w2],[w1,w4,w0,w11,w119],[w8,w1,w7,w0,w119],[w8,w1,w39,w0,w2],[w8,w1,w43,w0,w2],[w6,w90,w1,w7,w0],[w90,w1,w4,w0,w11],[w8,w90,w1,w7,w0],[w9,w38,w1,w10,w2],[w6,w5,w38,w7,w0],[w6,w38,w91,w0,w2],[w108,w38,w1,w0,w2],[w8,w38,w1,w11,w2],[w268,w1,w7,w0,w2],[w9,w8,w1,w213,w2],[w6,w1,w3,w0,w135],[w8,w1,w3,w0,w135],[w6,w1,w3,w0,w86],[w8,w1,w3,w0,w86],[w321,w1,w3,w0,w86],[w109,w1,w3,w10,w2],[w8,w1,w3,w291,w2],[w1,w4,w0,w16,w249],[w1,w3,w0,w521,w2],[w9,w322,w1,w0,w2],[w322,w1,w7,w0,w2],[w1,w146,w4,w0,w16],[w8,w1,w146,w7,w0],[w52,w146,w3,w4,w0],[w9,w50,w1,w10,w2],[w50,w6,w5,w7,w0],[w8,w50,w1,w11,w2],[w1,w3,w10,w80,w2],[w9,w34,w1,w10,w2],[w6,w1,w7,w0,w111],[w6,w1,w292,w0,w2],[w6,w92,w1,w7,w0],[w6,w5,w34,w7,w0],[w9,w6,w1,w10,w2],[w1,w3,w10,w15,w2],[w12,w3,w0,w10,w2],[w5,w3,w0,w10,w2],[w9,w1,w10,w2],[w1,w7,w0,w10,w2],[w14,w1,w3,w10,w2],[w19,w12,w3,w0,w2],[w19,w5,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 39 [13170431579066751964,17563841754895336901,3419075577287335153,1220492339463959991,14537636437598605212,2364281081]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w19,w1,w7,w0,w2],[w6,w5,w3,w0,w44],[w6,w1,w70,w0,w2],[w6,w5,w46,w3,w0],[w9,w6,w12,w0,w2],[w6,w12,w7,w0,w2],[w6,w1,w7,w0,w13],[w6,w5,w1,w7,w0],[w9,w6,w5,w0,w2],[w6,w5,w7,w0,w2],[w6,w5,w7,w0],[w6,w5,w3,w0,w20],[w14,w6,w5,w3,w0],[w18,w6,w1,w0,w2],[w6,w1,w0,w16,w2],[w6,w1,w0,w11,w2],[w6,w57,w3,w0,w2],[w6,w1,w27,w0,w2],[w8,w12,w3,w80,w2],[w5,w7,w4,w0,w80],[w8,w5,w3,w80,w2],[w9,w8,w1,w80,w2],[w1,w4,w80,w11,w2],[w8,w1,w7,w80,w2],[w5,w3,w28,w0,w2],[w1,w7,w28,w0,w2],[w1,w7,w4,w0,w247],[w234,w3,w4,w0,w2],[w98,w5,w7,w4,w0],[w1,w3,w0,w129,w2],[w9,w40,w1,w0,w2],[w40,w1,w7,w0,w2],[w18,w1,w4,w0,w111],[w1,w4,w0,w11,w111],[w8,w1,w7,w0,w111],[w1,w4,w0,w374,w2],[w8,w1,w292,w0,w2],[w9,w1,w42,w0,w2],[w18,w92,w1,w4,w0],[w92,w1,w4,w0,w11],[w8,w92,w1,w7,w0],[w92,w1,w27,w4,w0],[w34,w12,w4,w0,w16],[w18,w5,w34,w4,w0],[w5,w7,w412,w4,w0],[w413,w5,w7,w4,w0],[w5,w34,w4,w0,w11],[w8,w5,w34,w7,w0],[w5,w34,w27,w4,w0],[w1,w7,w71,w0,w2],[w8,w34,w1,w11,w2],[w323,w1,w7,w0,w2],[w53,w3,w22,w0,w13],[w53,w1,w7,w22,w0],[w136,w53,w1,w22,w0],[w140,w3,w22,w0,w2],[w60,w7,w22,w0,w13],[w1,w159,w22,w0,w2],[w214,w3,w22,w0,w2],[w36,w12,w3,w15,w2],[w5,w7,w22,w0,w15],[w36,w5,w3,w15,w2],[w9,w36,w1,w15,w2],[w1,w22,w15,w11,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 68 [6597206247597911180,14055606897785945179,14343890716684174299,10088617384621439695,1099142327907184671,11959976493082182388,13617887978799298127,142076966264311789,5739269023075652159,17955829947217945591,3035956285901991]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_2 : List (List Nat) := [[w36,w1,w7,w15,w2],[w250,w36,w1,w15,w2],[w522,w1,w3,w0,w2],[w5,w3,w235,w0,w2],[w1,w7,w235,w0,w2],[w1,w7,w22,w0,w58],[w21,w5,w7,w22,w0],[w168,w1,w22,w0,w2],[w17,w3,w0,w2,w13],[w24,w17,w3,w0,w2],[w1,w17,w7,w0,w2],[w31,w7,w22,w0,w13],[w55,w31,w3,w22,w2],[w31,w3,w84,w0,w2],[w1,w156,w22,w0,w2],[w31,w1,w22,w11,w2],[w36,w31,w1,w7,w2],[w1,w3,w0,w523,w2],[w524,w1,w3,w0,w2],[w9,w236,w1,w0,w2],[w236,w1,w7,w0,w2],[w36,w1,w3,w54,w2],[w12,w1,w22,w0,w16],[w18,w1,w22,w0,w13],[w1,w22,w0,w183,w2],[w1,w22,w0,w11,w13],[w36,w1,w7,w0,w13],[w1,w22,w0,w120,w2],[w36,w1,w39,w0,w2],[w36,w1,w43,w0,w2],[w9,w1,w84,w0,w2],[w414,w1,w3,w0,w2],[w36,w1,w3,w59,w2],[w184,w1,w22,w0,w2],[w24,w1,w22,w0,w16],[w9,w1,w22,w33,w2],[w36,w1,w3,w33,w2],[w18,w5,w1,w22,w0],[w5,w7,w47,w22,w0],[w45,w5,w7,w22,w0],[w5,w1,w22,w0,w11],[w36,w5,w1,w7,w0],[w36,w5,w1,w3,w20],[w5,w1,w27,w22,w0],[w9,w525,w1,w0,w2],[w9,w1,w22,w0,w186],[w9,w115,w1,w22,w0],[w18,w36,w1,w0,w2],[w324,w9,w1,w0,w2],[w36,w1,w0,w16,w2],[w324,w1,w0,w16,w2],[w324,w1,w0,w2],[w1,w22,w0,w16,w20],[w14,w1,w22,w0,w16],[w9,w36,w1,w2,w20],[w9,w48,w22,w0,w2],[w9,w78,w22,w0,w2],[w1,w7,w375,w0,w2],[w36,w1,w7,w11,w2],[w36,w1,w0,w11,w2],[w36,w1,w11,w2],[w1,w22,w32,w11,w2],[w14,w1,w22,w11,w2],[w1,w526,w7,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_2 : LevelN true s10_T 4 s10_d_4_2 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 54 [17599842992913644159,18162842469569348877,6051729282206875488,16090235347493452671,17744007667603733328,13568210154284744663,9190921021399562303,1044586661238650362,6873613210638089855,39714164219]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_3 : List (List Nat) := [[w36,w69,w1,w7,w2],[w527,w36,w1,w0,w2],[w528,w36,w1,w0,w2],[w309,w1,w7,w0,w2],[w48,w7,w22,w0,w2],[w78,w7,w22,w0,w2],[w19,w250,w1,w0,w2],[w36,w1,w0,w376,w2],[w415,w250,w1,w0,w2],[w250,w36,w1,w2,w20],[w36,w87,w3,w0,w2],[w36,w78,w3,w0,w2],[w36,w1,w529,w0,w2],[w36,w1,w27,w0,w2],[w36,w57,w1,w3,w2],[w36,w1,w52,w3,w2],[w36,w52,w3,w2],[w36,w48,w3,w0,w2],[w18,w48,w22,w0,w2],[w187,w48,w22,w0,w2],[w18,w78,w22,w0,w2],[w64,w1,w4,w10,w2],[w9,w12,w4,w10,w2],[w8,w12,w3,w10,w2],[w9,w5,w4,w10,w2],[w5,w7,w4,w0,w10],[w8,w5,w3,w10,w2],[w14,w5,w3,w4,w10],[w9,w8,w1,w10,w2],[w102,w9,w1,w10,w2],[w9,w1,w325,w10,w2],[w18,w1,w4,w10,w2],[w1,w4,w16,w10,w2],[w9,w1,w28,w10,w2],[w98,w9,w1,w10,w2],[w9,w1,w51,w10,w2],[w41,w9,w1,w10,w2],[w8,w1,w7,w10,w2],[w1,w7,w4,w0,w126],[w1,w17,w3,w10,w2],[w1,w3,w99,w10,w2],[w93,w3,w0,w10,w2],[w121,w3,w0,w10,w2],[w1,w77,w0,w10,w2],[w1,w3,w83,w10,w2],[w65,w1,w4,w10,w2],[w63,w3,w4,w0,w2],[w19,w5,w7,w4,w0],[w19,w1,w4,w11,w2],[w9,w1,w4,w293,w2],[w6,w5,w70,w4,w0],[w5,w1,w70,w4,w0],[w1,w4,w0,w16,w44],[w1,w4,w0,w207,w2],[w8,w1,w70,w0,w2],[w17,w3,w0,w2,w44],[w9,w1,w4,w96,w2],[w274,w1,w4,w96,w2],[w1,w46,w4,w0,w16],[w6,w12,w4,w0,w16],[w6,w3,w416,w0,w2],[w165,w6,w12,w0,w2],[w6,w12,w77,w0,w2],[w103,w6,w5,w7,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_3 : LevelN true s10_T 4 s10_d_4_3 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 49 [11210570395329203083,10017237982146256640,18338648857559867881,4679398093343381005,1007784927670169743,10350100010740764502,7058864250640380656,14420387408504813343,5639678]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_4 : List (List Nat) := [[w6,w5,w199,w7,w0],[w18,w6,w5,w4,w0],[w6,w5,w7,w51,w0],[w41,w6,w5,w7,w0],[w5,w7,w123,w4,w0],[w294,w5,w7,w4,w0],[w6,w5,w122,w7,w0],[w147,w6,w5,w7,w0],[w6,w5,w4,w0,w11],[w6,w5,w7,w72,w0],[w8,w6,w5,w7,w0],[w417,w6,w3,w0,w2],[w165,w6,w5,w0,w2],[w6,w5,w3,w0,w295],[w177,w6,w5,w3,w0],[w6,w5,w77,w0,w2],[w6,w5,w27,w4,w0],[w9,w6,w269,w0,w2],[w9,w6,w148,w0,w2],[w270,w6,w1,w0,w2],[w180,w6,w1,w0,w2],[w9,w6,w93,w0,w2],[w9,w6,w121,w0,w2],[w1,w122,w123,w0,w2],[w1,w7,w4,w271,w2],[w6,w7,w326,w0,w2],[w6,w1,w72,w11,w2],[w8,w6,w1,w11,w2],[w6,w7,w124,w0,w2],[w6,w1,w209,w0,w2],[w210,w6,w1,w0,w2],[w6,w17,w7,w0,w2],[w6,w93,w7,w0,w2],[w6,w121,w7,w0,w2],[w6,w3,w418,w0,w2],[w6,w419,w3,w0,w2],[w6,w1,w272,w0,w2],[w6,w105,w1,w0,w2],[w6,w215,w3,w0,w2],[w6,w118,w3,w0,w2],[w6,w1,w251,w0,w2],[w6,w1,w327,w0,w2],[w9,w6,w1,w420,w2],[w6,w5,w3,w0,w421],[w6,w5,w328,w3,w0],[w6,w1,w328,w7,w0],[w9,w125,w1,w10,w2],[w125,w6,w5,w7,w0],[w125,w1,w123,w0,w2],[w9,w149,w1,w10,w2],[w6,w1,w3,w273,w2],[w6,w5,w296,w3,w0],[w422,w6,w5,w3,w0],[w6,w5,w149,w7,w0],[w6,w377,w1,w0,w2],[w6,w329,w12,w0,w2],[w6,w5,w329,w0,w2],[w6,w5,w3,w0,w423],[w6,w1,w378,w0,w2],[w6,w5,w424,w3,w0],[w6,w3,w530,w0,w2],[w171,w3,w84,w0,w2],[w171,w6,w5,w7,w0],[w6,w1,w379,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_4 : LevelN true s10_T 4 s10_d_4_4 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 65 [2235138711569615967,3428638737294294215,1081700772212165824,17735040081369694969,14560045239882100497,17964754430443190988,13488158793988247298,17379130317889085689,3396543353221431203,3432297957937890044,169849842]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_5 : List (List Nat) := [[w171,w6,w1,w11,w2],[w19,w9,w1,w10,w2],[w1,w3,w10,w172,w2],[w19,w12,w3,w10,w2],[w19,w5,w3,w10,w2],[w19,w1,w7,w10,w2],[w9,w103,w1,w10,w2],[w5,w3,w0,w10,w44],[w9,w1,w10,w2,w44],[w1,w70,w0,w10,w2],[w237,w1,w3,w10,w2],[w1,w252,w0,w10,w2],[w1,w3,w96,w10,w2],[w130,w9,w1,w10,w2],[w5,w46,w3,w0,w10],[w1,w3,w10,w181,w2],[w9,w1,w46,w10,w2],[w6,w64,w1,w10,w2],[w9,w6,w12,w10,w2],[w6,w12,w3,w0,w126],[w141,w6,w12,w3,w0],[w9,w6,w5,w10,w2],[w6,w5,w7,w0,w10],[w14,w6,w5,w3,w10],[w6,w5,w3,w0,w185],[w173,w6,w5,w3,w0],[w425,w9,w1,w10,w2],[w9,w330,w1,w10,w2],[w297,w9,w1,w10,w2],[w9,w426,w1,w10,w2],[w18,w6,w1,w10,w2],[w6,w1,w16,w10,w2],[w6,w1,w7,w0,w126],[w141,w6,w1,w7,w0],[w6,w1,w37,w10,w2],[w65,w6,w1,w10,w2],[w6,w1,w275,w0,w2],[w6,w1,w427,w0,w2],[w1,w10,w15,w25,w2],[w9,w1,w10,w15,w2],[w30,w3,w10,w15,w2],[w12,w3,w10,w15,w2],[w5,w3,w10,w15,w2],[w1,w216,w3,w10,w2],[w1,w7,w10,w15,w2],[w23,w1,w10,w15,w2],[w1,w3,w10,w49,w2],[w56,w1,w3,w10,w2],[w21,w9,w1,w10,w2],[w64,w1,w3,w10,w2],[w64,w1,w10,w2],[w428,w1,w3,w10,w2],[w1,w112,w3,w10,w2],[w31,w12,w3,w10,w2],[w31,w5,w3,w10,w2],[w31,w1,w7,w10,w2],[w23,w31,w1,w10,w2],[w9,w30,w1,w10,w2],[w1,w3,w10,w54,w2],[w5,w12,w3,w0,w10],[w9,w12,w1,w10,w2],[w12,w3,w10,w54,w2],[w217,w12,w3,w10,w2],[w531,w12,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_5 : LevelN true s10_T 4 s10_d_4_5 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 79 [17491188977680125868,13818155467877851090,3420499303160352245,13827737918174247123,1292971974046193909,10216431088258183711,13978751992295456303,2288386200051068827,17595517540218965500,18194788063861546808,5708609371393218573,17780128825745149435,17983119035713153293,10439198760190847245,10333806164011716089,12392146238484483060,690941917631]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_6 : List (List Nat) := [[w12,w73,w3,w10,w2],[w12,w0,w10,w25,w2],[w9,w12,w3,w10,w2],[w9,w12,w0,w10,w2],[w9,w12,w10,w2],[w12,w7,w0,w10,w2],[w23,w12,w0,w10,w2],[w12,w3,w32,w10,w2],[w14,w12,w3,w10,w2],[w12,w3,w0,w126,w10],[w141,w12,w3,w0,w10],[w9,w1,w10,w2,w13],[w1,w7,w0,w10,w13],[w1,w39,w0,w10,w2],[w14,w1,w3,w10,w13],[w55,w1,w3,w10,w2],[w1,w43,w0,w10,w2],[w1,w3,w59,w10,w2],[w24,w9,w1,w10,w2],[w9,w5,w1,w10,w2],[w5,w1,w7,w0,w10],[w14,w5,w1,w3,w10],[w157,w5,w3,w10,w2],[w56,w5,w3,w10,w2],[w5,w73,w3,w10,w2],[w5,w0,w10,w25,w2],[w9,w5,w3,w10,w2],[w9,w5,w0,w10,w2],[w9,w5,w10,w2],[w5,w7,w3,w0,w10],[w5,w7,w0,w10,w2],[w5,w7,w0,w10],[w35,w5,w3,w0,w10],[w23,w5,w0,w10,w2],[w5,w3,w32,w10,w2],[w5,w3,w0,w10,w20],[w14,w5,w3,w0,w10],[w14,w5,w3,w10,w2],[w14,w5,w3,w10],[w5,w3,w0,w10,w185],[w173,w5,w3,w0,w10],[w1,w3,w178,w10,w2],[w127,w1,w3,w10,w2],[w1,w73,w7,w10,w2],[w14,w1,w10,w25,w2],[w1,w0,w10,w29,w2],[w1,w91,w3,w10,w2],[w18,w1,w3,w10,w2],[w1,w3,w16,w10,w2],[w9,w1,w331,w10,w2],[w9,w1,w7,w10,w2],[w35,w9,w1,w10,w2],[w18,w1,w0,w10,w2],[w1,w0,w16,w10,w2],[w9,w1,w10,w2,w20],[w9,w14,w1,w10,w2],[w134,w9,w1,w10,w2],[w9,w1,w91,w10,w2],[w109,w9,w1,w10,w2],[w9,w150,w1,w10,w2],[w9,w1,w532,w10,w2],[w18,w9,w1,w10,w2],[w18,w1,w10,w2],[w9,w1,w10,w2,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_6 : LevelN true s10_T 4 s10_d_4_6 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 180 [18320408048626011533,13792852157392701965,17838628441588472827,1007575824708026112,1004601663733948362,9871713881475309450,17910804654473674175,13829427179360948213,5408246668532247551,1005908619017714111,12745005585979727691,10355173782270316022,15352720525073797369,17577672237512602111,8057203889573818157,17316119534695856370,5712517334044581874,13897922604942691837,2273421706622930429,15050756175217754363,17613346205764354288,16086595033358085392,1007838561350653695,16097818693437697869,17446764626044190112,14780555564700113924,11255049004143875321,17561382070611400559,16112819283992484998,11592252179869924304,15928667350921771442,11244940710860659612,16203703029513780879,5624419656798178801,1083672677613691103,17311638016126608375,1006290144534319056,747558760266]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_7 : List (List Nat) := [[w94,w9,w1,w10,w2],[w9,w1,w16,w10,w2],[w1,w16,w10,w2],[w9,w1,w126,w10,w2],[w9,w1,w10,w2,w185],[w141,w9,w1,w10,w2],[w173,w9,w1,w10,w2],[w1,w174,w7,w10,w2],[w1,w0,w10,w11,w2],[w18,w1,w7,w10,w2],[w1,w7,w32,w10,w2],[w14,w1,w7,w10,w2],[w1,w7,w0,w126,w10],[w141,w1,w7,w0,w10],[w95,w3,w0,w10,w2],[w114,w3,w0,w10,w2],[w1,w3,w81,w10,w2],[w1,w0,w37,w10,w2],[w1,w37,w10,w2],[w23,w1,w32,w10,w2],[w14,w23,w1,w10,w2],[w1,w3,w10,w117,w2],[w65,w1,w3,w10,w2],[w65,w1,w10,w2],[w533,w1,w3,w10,w2],[w74,w3,w0,w10,w2],[w57,w3,w0,w10,w2],[w1,w27,w0,w10,w2],[w1,w48,w3,w10,w2],[w18,w14,w1,w10,w2],[w106,w14,w1,w10,w2],[w1,w158,w3,w10,w2],[w14,w1,w3,w126,w10],[w141,w14,w1,w3,w10],[w1,w275,w0,w10,w2],[w228,w3,w0,w10,w2],[w1,w427,w0,w10,w2],[w6,w5,w3,w0,w218],[w6,w1,w240,w0,w2],[w6,w5,w3,w0,w172],[w19,w5,w3,w0,w44],[w19,w1,w70,w0,w2],[w19,w5,w46,w3,w0],[w6,w63,w3,w0,w2],[w19,w6,w5,w7,w0],[w19,w6,w1,w11,w2],[w19,w105,w1,w0,w2],[w17,w3,w0,w2,w218],[w19,w215,w3,w0,w2],[w19,w17,w7,w0,w2],[w19,w5,w3,w0,w218],[w19,w118,w3,w0,w2],[w19,w1,w240,w0,w2],[w19,w5,w3,w0,w172],[w1,w63,w3,w0,w2],[w19,w5,w12,w3,w0],[w19,w63,w3,w0,w2],[w12,w63,w3,w0,w2],[w63,w3,w0,w2],[w19,w12,w0,w25,w2],[w19,w9,w12,w0,w2],[w19,w12,w7,w0,w2],[w19,w23,w12,w0,w2],[w19,w1,w7,w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_7 : LevelN true s10_T 4 s10_d_4_7 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 120 [17469408039049158556,17771450059257339657,17996559727683755963,11592015846894984717,10319710192213560824,1084788686011103679,18365924991081439035,17388150831186276100,17009524525901863949,1004812705511097455,18325073276501548847,1084538464463813645,14481829968590469575,17496730611245059996,16112820696909930488,8573099767065277424,5696474977678061775,1084802772881694943,1004741761579544799,17793968224903159647,17496398755813879565,16135319860576178096,1007382310176029168,18226313703634841471,16140634978133204749,17933035610546499585,134893553182629798,6971744496]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_8 : List (List Nat) := [[w19,w1,w39,w0,w2],[w534,w1,w3,w0,w2],[w19,w1,w43,w0,w2],[w19,w1,w3,w33,w2],[w19,w5,w1,w7,w0],[w19,w5,w3,w33,w2],[w19,w5,w88,w3,w2],[w19,w5,w0,w25,w2],[w19,w9,w5,w0,w2],[w19,w5,w7,w3,w0],[w19,w5,w7,w0,w2],[w19,w5,w7,w0],[w35,w19,w5,w3,w0],[w19,w23,w5,w0,w2],[w19,w5,w3,w0,w20],[w19,w14,w5,w3,w0],[w19,w1,w25,w2,w20],[w19,w1,w0,w29,w2],[w19,w18,w1,w0,w2],[w19,w1,w0,w16,w2],[w19,w1,w3,w11,w2],[w19,w1,w7,w11,w2],[w19,w1,w0,w11,w2],[w19,w1,w11,w2],[w19,w69,w1,w7,w2],[w19,w95,w3,w0,w2],[w19,w114,w3,w0,w2],[w19,w1,w0,w37,w2],[w19,w74,w3,w0,w2],[w19,w57,w3,w0,w2],[w19,w1,w27,w0,w2],[w68,w3,w84,w0,w2],[w253,w6,w12,w0,w2],[w9,w6,w12,w68,w2],[w253,w6,w5,w0,w2],[w6,w5,w3,w0,w429],[w6,w430,w5,w3,w0],[w9,w6,w5,w68,w2],[w6,w5,w68,w7,w0],[w14,w6,w5,w68,w3],[w384,w6,w1,w0,w2],[w6,w1,w535,w0,w2],[w6,w1,w385,w0,w2],[w18,w6,w1,w68,w2],[w6,w1,w68,w16,w2],[w6,w1,w386,w0,w2],[w6,w1,w536,w0,w2],[w6,w1,w68,w37,w2],[w9,w6,w1,w293,w2],[w1,w537,w3,w0,w2],[w5,w46,w3,w0,w44],[w6,w12,w70,w0,w2],[w6,w1,w70,w0,w13],[w6,w5,w1,w70,w0],[w6,w332,w3,w0,w2],[w6,w5,w7,w0,w44],[w23,w6,w5,w0,w44],[w6,w5,w70,w0,w2],[w6,w5,w332,w3,w0],[w6,w332,w3,w0,w44],[w6,w5,w0,w25,w44],[w9,w6,w5,w0,w44],[w6,w5,w70,w3,w0],[w6,w5,w70,w0,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_8 : LevelN true s10_T 4 s10_d_4_8 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 85 [5718716866374726303,9003715688188046591,18189859626487446303,17926799111201595209,12462862523285753844,17802649040262448847,11461085593802612646,11474312109214202895,13974915221233281521,12438083528981974266,15281240550132683231,5834026001349197048,17771039184872337423,17771094306434305808,1124663905265770352,14965775978034307314,13055]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_9 : List (List Nat) := [[w6,w5,w70,w0],[w431,w6,w5,w0,w44],[w237,w6,w5,w3,w0],[w6,w254,w70,w0,w2],[w6,w1,w0,w388,w2],[w6,w1,w0,w16,w44],[w266,w6,w1,w0,w2],[w6,w1,w0,w380,w2],[w6,w1,w387,w0,w2],[w6,w1,w0,w207,w2],[w6,w12,w252,w0,w2],[w6,w5,w252,w0,w2],[w274,w6,w1,w0,w2],[w9,w6,w1,w96,w2],[w1,w46,w3,w96,w2],[w6,w12,w3,w96,w2],[w6,w5,w3,w96,w2],[w274,w6,w1,w96,w2],[w6,w1,w7,w96,w2],[w6,w12,w3,w241,w2],[w6,w5,w3,w241,w2],[w6,w1,w7,w241,w2],[w130,w5,w46,w3,w0],[w130,w6,w5,w7,w0],[w381,w6,w1,w0,w2],[w6,w5,w46,w7,w0],[w23,w6,w5,w46,w0],[w5,w254,w46,w3,w0],[w432,w6,w5,w3,w0],[w6,w5,w3,w0,w181],[w6,w5,w46,w0,w25],[w9,w6,w5,w46,w0],[w6,w1,w181,w25,w2],[w6,w1,w46,w0,w16],[w136,w6,w1,w0,w2],[w151,w6,w5,w0,w2],[w6,w5,w3,w0,w100],[w6,w1,w7,w0,w100],[w6,w1,w188,w0,w2],[w6,w1,w188,w0,w100],[w6,w5,w53,w3,w0],[w6,w53,w1,w7,w0],[w136,w6,w53,w1,w0],[w6,w5,w60,w7,w0],[w6,w1,w159,w0,w2],[w6,w5,w7,w0,w15],[w6,w5,w3,w0,w49],[w6,w1,w15,w11,w2],[w23,w6,w1,w0,w49],[w79,w23,w6,w1,w0],[w6,w1,w255,w0,w2],[w6,w1,w200,w0,w2],[w538,w6,w1,w0,w2],[w6,w1,w7,w0,w75],[w6,w1,w256,w0,w2],[w6,w1,w7,w0,w58],[w21,w6,w5,w7,w0],[w6,w167,w1,w0,w2],[w6,w168,w1,w0,w2],[w6,w64,w12,w0,w2],[w6,w5,w64,w0,w2],[w6,w5,w3,w0,w298],[w6,w1,w278,w0,w2],[w6,w5,w112,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_9 : LevelN true s10_T 4 s10_d_4_9 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 73 [18229746518004202559,1287784258311352847,16140054852797992443,15068472542172608384,1287995537310715739,17303356520084214782,17383873662639079965,15491660484818436637,2666074358309912111,17519529608223781455,17599826506464309789,10439135157654864413,2160262512818124995,6875041655124574034,1006448396524835824,17879817745578614681,6269197]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_10 : List (List Nat) := [[w6,w31,w5,w7,w0],[w6,w1,w156,w0,w2],[w6,w31,w1,w11,w2],[w6,w310,w1,w0,w2],[w6,w5,w3,w84,w0],[w6,w1,w313,w0,w2],[w6,w5,w3,w0,w54],[w6,w89,w3,w0,w2],[w6,w12,w39,w0,w2],[w6,w5,w12,w7,w0],[w9,w6,w5,w12,w0],[w6,w12,w1,w0,w16],[w6,w12,w313,w0,w2],[w9,w6,w84,w0,w2],[w217,w3,w84,w0,w2],[w9,w12,w84,w0,w2],[w414,w12,w3,w0,w2],[w6,w276,w12,w0,w2],[w12,w3,w211,w0,w2],[w212,w12,w3,w0,w2],[w6,w12,w0,w29,w2],[w6,w12,w3,w0,w113],[w6,w12,w3,w0,w16],[w18,w6,w12,w0,w2],[w9,w6,w12,w0,w113],[w9,w6,w12,w0,w16],[w6,w12,w0,w16,w2],[w6,w12,w0,w16],[w6,w12,w0,w11,w2],[w6,w12,w0,w37,w2],[w23,w6,w12,w32,w0],[w61,w23,w6,w12,w0],[w12,w3,w0,w160,w2],[w169,w12,w3,w0,w2],[w65,w6,w12,w0,w2],[w6,w433,w3,w0,w2],[w6,w12,w27,w0,w2],[w161,w12,w3,w0,w2],[w137,w12,w3,w0,w2],[w6,w144,w3,w0,w2],[w6,w12,w131,w0,w2],[w6,w5,w7,w0,w13],[w6,w5,w39,w0,w2],[w6,w1,w0,w29,w13],[w6,w1,w0,w219,w2],[w18,w6,w1,w0,w13],[w182,w6,w1,w0,w2],[w6,w1,w0,w183,w2],[w6,w1,w0,w11,w13],[w6,w1,w244,w0,w2],[w6,w1,w0,w120,w2],[w6,w1,w27,w0,w13],[w6,w5,w43,w0,w2],[w142,w6,w1,w0,w2],[w24,w6,w5,w7,w0],[w184,w6,w1,w0,w2],[w24,w6,w1,w0,w16],[w9,w6,w1,w33,w2],[w6,w5,w1,w0,w29],[w18,w6,w5,w1,w0],[w6,w5,w132,w7,w0],[w6,w5,w7,w47,w0],[w45,w6,w5,w7,w0],[w104,w6,w5,w7,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_10 : LevelN true s10_T 4 s10_d_4_10 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 79 [2157328769412467803,17924223291602591650,11238549230754705949,13987612140587710271,1008463953929703903,14307903159483735818,2158527005295698943,2440786131246178290,13774837792706103804,6846348796937348859,16140053117475437810,18429628934566837152,17705253437345483277,18284483627244798749,18428707640739827481,16085465836543802567,7142134178631644336]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_11 : List (List Nat) := [[w6,w5,w1,w0,w11],[w6,w5,w1,w27,w0],[w6,w5,w254,w7,w0],[w6,w5,w201,w7,w0],[w169,w5,w3,w0,w2],[w6,w5,w277,w0,w2],[w6,w157,w5,w7,w0],[w9,w6,w5,w33,w2],[w6,w5,w7,w0,w33],[w14,w6,w5,w3,w33],[w56,w6,w5,w7,w0],[w5,w3,w232,w0,w2],[w137,w5,w3,w0,w2],[w434,w6,w5,w0,w2],[w9,w6,w5,w88,w2],[w6,w5,w88,w7,w0],[w14,w6,w5,w88,w3],[w5,w3,w211,w0,w2],[w212,w5,w3,w0,w2],[w6,w5,w3,w0,w299],[w127,w6,w5,w3,w0],[w6,w5,w73,w7,w0],[w6,w5,w0,w25,w20],[w14,w6,w5,w0,w25],[w6,w5,w0,w29,w2],[w6,w5,w0,w29],[w18,w6,w5,w3,w0],[w94,w6,w5,w3,w0],[w9,w6,w5,w7,w0],[w35,w9,w6,w5,w0],[w18,w9,w6,w5,w0],[w18,w6,w5,w0,w2],[w18,w6,w5,w0],[w94,w9,w6,w5,w0],[w6,w5,w0,w16,w2],[w9,w6,w5,w0,w20],[w9,w14,w6,w5,w0],[w35,w6,w5,w7,w0],[w6,w5,w3,w123,w0],[w6,w5,w3,w0,w11],[w6,w5,w0,w11,w2],[w6,w5,w7,w32,w0],[w6,w5,w7,w0,w20],[w61,w6,w5,w7,w0],[w14,w6,w5,w7,w0],[w280,w6,w5,w7,w0],[w6,w5,w7,w123,w0],[w294,w6,w5,w7,w0],[w6,w5,w296,w7,w0],[w6,w5,w7,w257,w0],[w6,w5,w174,w7,w0],[w6,w5,w7,w0,w11],[w6,w5,w0,w11],[w18,w6,w5,w7,w0],[w69,w6,w5,w7,w0],[w6,w435,w5,w3,w0],[w6,w5,w3,w0,w81],[w6,w5,w0,w37,w2],[w23,w6,w5,w0,w20],[w14,w23,w6,w5,w0],[w5,w3,w0,w160,w2],[w65,w6,w5,w0,w2],[w6,w5,w27,w0,w2],[w14,w6,w5,w3,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_11 : LevelN true s10_T 4 s10_d_4_11 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 147 [3889458471226962591,1005251986380402911,5545162486679821179,16114756849349555295,5707467483265235761,5747470514165619186,17987136051056958707,14109917356931116953,2236021005239389691,18436543972873323485,2161498831482965809,6898575630359346658,1724948652274681589,18117929620639707919,18384221155032850281,3295716820949036885,11473467672259293116,11482815636577252314,16121193167703717372,15347082539461572929,16119541931244978815,2161237300776664129,14338270920907268084,11469821355834470783,9204411087656540660,5899691260321205745,14222363285198418163,2160536302167854587,10323690687948775332,1603985060186620]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_12 : List (List Nat) := [[w6,w5,w333,w3,w0],[w6,w5,w144,w3,w0],[w6,w144,w3,w0,w20],[w6,w5,w27,w3,w0],[w6,w5,w27,w0,w20],[w6,w5,w27,w0],[w162,w6,w5,w0,w20],[w161,w5,w3,w0,w2],[w6,w5,w131,w0,w2],[w6,w334,w5,w3,w0],[w18,w14,w6,w5,w0],[w106,w14,w6,w5,w0],[w6,w5,w158,w3,w0],[w1,w7,w211,w0,w2],[w212,w1,w7,w0,w2],[w6,w436,w3,w0,w2],[w127,w6,w1,w7,w0],[w6,w57,w0,w25,w2],[w6,w1,w0,w29,w20],[w14,w6,w1,w0,w29],[w6,w335,w0,w29,w2],[w6,w336,w0,w29,w2],[w6,w238,w3,w0,w2],[w6,w239,w3,w0,w2],[w1,w3,w0,w279,w2],[w6,w1,w7,w0,w16],[w9,w6,w1,w11,w2],[w9,w6,w95,w0,w2],[w9,w6,w114,w0,w2],[w9,w6,w1,w81,w2],[w9,w6,w1,w0,w382],[w9,w6,w1,w0,w383],[w134,w6,w91,w0,w2],[w9,w6,w1,w0,w135],[w9,w6,w1,w0,w86],[w9,w6,w1,w0,w186],[w9,w6,w115,w1,w0],[w18,w6,w1,w0,w16],[w18,w6,w1,w11,w2],[w9,w6,w311,w0,w2],[w9,w6,w238,w0,w2],[w9,w6,w239,w0,w2],[w9,w6,w312,w0,w2],[w9,w1,w0,w279,w2],[w314,w9,w1,w0,w2],[w1,w0,w16,w279,w2],[w314,w1,w0,w16,w2],[w6,w1,w0,w16,w20],[w14,w6,w1,w0,w16],[w9,w6,w74,w0,w2],[w9,w6,w57,w0,w2],[w6,w95,w7,w0,w2],[w6,w114,w7,w0,w2],[w6,w128,w3,w0,w2],[w280,w1,w123,w0,w2],[w6,w1,w7,w271,w2],[w6,w1,w7,w389,w2],[w6,w1,w7,w273,w2],[w6,w390,w1,w7,w2],[w6,w1,w7,w97,w2],[w6,w242,w1,w7,w2],[w1,w7,w391,w0,w2],[w392,w1,w7,w0,w2],[w6,w143,w7,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_12 : LevelN true s10_T 4 s10_d_4_12 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 65 [13560613146490437535,5899534728595218237,4980413585678084086,572311056847139023,8572410435907481935,5745764069664028507,17429175993631725054,16090813859742297613,16203835948264977888,2159965170313334266,18289363440924483331,18415101357398660381,2160392873820491277,4746763349725929412,6906822197609963007,1462]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_13 : List (List Nat) := [[w6,w128,w7,w0,w2],[w6,w143,w0,w11,w2],[w6,w128,w0,w11,w2],[w6,w1,w32,w11,w2],[w14,w6,w1,w11,w2],[w393,w1,w7,w0,w2],[w394,w1,w7,w0,w2],[w1,w7,w0,w160,w2],[w169,w1,w7,w0,w2],[w6,w74,w7,w0,w2],[w6,w57,w7,w0,w2],[w337,w6,w1,w0,w2],[w161,w1,w7,w0,w2],[w137,w1,w7,w0,w2],[w6,w52,w7,w0,w2],[w6,w101,w7,w0,w2],[w6,w1,w243,w0,w2],[w1,w0,w37,w539,w2],[w540,w1,w0,w37,w2],[w6,w1,w32,w37,w2],[w14,w6,w1,w37,w2],[w23,w1,w0,w160,w2],[w23,w6,w57,w0,w2],[w23,w161,w1,w0,w2],[w23,w6,w52,w0,w2],[w202,w6,w1,w3,w2],[w6,w74,w27,w0,w2],[w6,w57,w27,w0,w2],[w162,w6,w57,w0,w2],[w14,w161,w1,w3,w2],[w395,w6,w1,w0,w2],[w6,w187,w1,w0,w2],[w1,w7,w4,w0,w58],[w21,w5,w7,w4,w0],[w136,w1,w4,w0,w13],[w136,w5,w1,w4,w0],[w133,w1,w7,w0,w13],[w133,w1,w39,w0,w2],[w133,w5,w1,w7,w0],[w5,w1,w188,w4,w0],[w53,w1,w4,w37,w2],[w53,w1,w39,w4,w0],[w53,w1,w4,w37],[w53,w3,w4,w148,w0],[w53,w1,w77,w4,w0],[w541,w53,w1,w4,w0],[w203,w1,w3,w107,w2],[w19,w203,w1,w3,w2],[w203,w1,w3,w542,w2],[w203,w543,w1,w3,w2],[w203,w1,w7,w4,w2],[w1,w159,w4,w15,w2],[w544,w1,w3,w15,w2],[w428,w1,w3,w15,w2],[w140,w1,w7,w4,w0],[w1,w159,w4,w0,w13],[w1,w7,w4,w0,w437],[w5,w1,w159,w4,w0],[w21,w30,w3,w15,w2],[w21,w17,w3,w15,w2],[w21,w5,w7,w4,w15],[w214,w3,w204,w0,w2],[w545,w12,w3,w0,w2],[w214,w3,w0,w107,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_13 : LevelN true s10_T 4 s10_d_4_13 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 41 [2157806823709473487,3827495217858846645,17705263470388575391,11825878357291013149,16088298213393537835,17356702668228385873,8588960380444688627,14132822519839766283,238]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_14 : List (List Nat) := [[w5,w7,w4,w0,w15],[w12,w4,w0,w16,w15],[w12,w4,w15,w11,w2],[w220,w3,w0,w15,w2],[w546,w3,w0,w15,w2],[w63,w3,w0,w15,w2],[w1,w4,w15,w11,w13],[w5,w43,w4,w0,w15],[w5,w1,w4,w15,w11],[w5,w1,w200,w4,w0],[w5,w7,w4,w33,w15],[w5,w88,w7,w4,w15],[w5,w52,w7,w4,w0],[w5,w4,w15,w25,w20],[w5,w4,w0,w15,w29],[w18,w5,w4,w0,w15],[w5,w3,w4,w15,w11],[w5,w4,w15,w11,w2],[w5,w7,w4,w15,w11],[w5,w4,w0,w15,w11],[w5,w4,w15,w11],[w69,w5,w7,w4,w15],[w5,w7,w4,w0,w176],[w338,w5,w7,w4,w0],[w5,w7,w0,w15,w26],[w8,w5,w7,w0,w15],[w5,w7,w163,w4,w0],[w5,w7,w0,w15,w107],[w19,w5,w7,w0,w15],[w19,w5,w3,w0,w49],[w5,w27,w4,w0,w15],[w5,w200,w4,w0,w15],[w1,w4,w15,w11,w2],[w1,w4,w0,w29,w152],[w1,w4,w0,w547,w2],[w56,w1,w4,w0,w29],[w1,w4,w0,w16,w49],[w79,w1,w4,w0,w16],[w189,w9,w1,w0,w2],[w9,w1,w339,w0,w2],[w9,w1,w4,w33,w2],[w19,w1,w3,w0,w135],[w19,w1,w3,w0,w86],[w1,w15,w11,w26,w2],[w8,w1,w15,w11,w2],[w143,w4,w15,w11,w2],[w128,w4,w15,w11,w2],[w1,w163,w4,w11,w2],[w1,w15,w11,w107,w2],[w19,w1,w15,w11,w2],[w1,w4,w97,w11,w2],[w1,w4,w49,w11,w2],[w56,w1,w4,w11,w2],[w1,w396,w7,w0,w2],[w30,w7,w0,w15,w2],[w17,w7,w0,w15,w2],[w189,w1,w7,w0,w2],[w1,w4,w0,w37,w49],[w79,w1,w4,w0,w37],[w23,w17,w0,w15,w2],[w8,w23,w1,w0,w49],[w79,w8,w23,w1,w0],[w19,w23,w1,w0,w49],[w79,w19,w23,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_14 : LevelN true s10_T 4 s10_d_4_14 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 82 [3403865003398841647,3023359968976247285,5707456901036242127,13183495517571601151,16137837809791464351,2746616750426157153,14939272978097895199,17926806267293474296,2746624857220253213,17537543860097960575,16117348389895876532,12462900463390620928,7052362267316609503,12400131549530402039,17753717136538071215,7052520596868904477,16111097661005695732,17415321626120944225,42525]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_15 : List (List Nat) := [[w189,w23,w1,w0,w49],[w30,w3,w0,w49,w2],[w56,w30,w3,w0,w2],[w548,w1,w3,w0,w2],[w17,w3,w0,w2,w152],[w79,w17,w3,w0,w2],[w8,w1,w255,w0,w2],[w8,w1,w200,w0,w2],[w8,w1,w3,w33,w2],[w549,w1,w3,w0,w2],[w17,w3,w10,w15,w2],[w19,w1,w255,w0,w2],[w19,w1,w200,w0,w2],[w550,w1,w3,w4,w0],[w551,w3,w0,w49,w2],[w1,w7,w164,w0,w58],[w140,w3,w164,w0,w2],[w21,w5,w7,w164,w0],[w1,w7,w28,w0,w75],[w1,w256,w28,w0,w2],[w1,w7,w28,w0,w58],[w21,w5,w7,w28,w0],[w5,w7,w28,w4,w0],[w9,w12,w28,w0,w2],[w12,w7,w28,w0,w2],[w1,w7,w28,w0,w13],[w1,w39,w28,w0,w2],[w5,w1,w7,w28,w0],[w5,w28,w0,w25,w2],[w9,w5,w28,w0,w2],[w5,w7,w3,w28,w0],[w5,w7,w28,w0,w2],[w5,w7,w28,w0],[w35,w5,w3,w28,w0],[w23,w5,w28,w0,w2],[w5,w3,w28,w0,w438],[w340,w5,w3,w28,w0],[w5,w3,w28,w0,w20],[w14,w5,w3,w28,w0],[w1,w28,w0,w29,w2],[w18,w1,w28,w0,w2],[w1,w28,w0,w16,w2],[w1,w28,w0,w11,w2],[w95,w3,w28,w0,w2],[w1,w28,w0,w37,w2],[w1,w397,w28,w0,w2],[w57,w3,w28,w0,w2],[w1,w27,w28,w0,w2],[w9,w1,w258,w0,w2],[w1,w7,w258,w0,w2],[w153,w1,w4,w0,w16],[w153,w30,w3,w0,w2],[w1,w4,w0,w29,w75],[w1,w4,w0,w552,w2],[w18,w1,w4,w0,w75],[w1,w4,w0,w11,w75],[w8,w1,w7,w0,w75],[w8,w1,w256,w0,w2],[w17,w3,w0,w2,w75],[w8,w1,w439,w0,w2],[w9,w1,w440,w0,w2],[w259,w1,w4,w0,w16],[w259,w17,w3,w0,w2],[w1,w4,w0,w58,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_15 : LevelN true s10_T 4 s10_d_4_15 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 45 [1941526042376061359,17358016138654212575,16094529110315746845,17734600356288920929,4680383006731297247,18330177248754168287,16113006583304281872,17994923280379739233,16136412795517208349,16080934189392392817,864075061785713]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_16 : List (List Nat) := [[w18,w1,w4,w0,w58],[w1,w4,w0,w58,w11],[w1,w7,w0,w58,w26],[w8,w1,w7,w0,w58],[w1,w4,w37,w58,w2],[w30,w3,w0,w58,w2],[w1,w27,w4,w0,w58],[w21,w12,w4,w0,w16],[w21,w9,w12,w26,w2],[w21,w220,w3,w0,w2],[w21,w140,w7,w4,w0],[w5,w140,w7,w4,w0],[w21,w5,w4,w0,w29],[w21,w18,w5,w4,w0],[w21,w9,w5,w26,w2],[w21,w9,w5,w4,w20],[w5,w7,w341,w4,w0],[w197,w5,w7,w4,w0],[w21,w5,w4,w0,w11],[w21,w5,w7,w0,w26],[w21,w8,w5,w7,w0],[w21,w5,w4,w37,w2],[w21,w14,w5,w3,w26],[w21,w8,w5,w3,w20],[w21,w5,w27,w4,w0],[w21,w18,w1,w26,w2],[w21,w1,w16,w26,w2],[w21,w9,w30,w1,w2],[w1,w7,w282,w0,w2],[w21,w8,w1,w11,w2],[w21,w30,w7,w0,w2],[w21,w17,w7,w0,w2],[w21,w8,w1,w37,w2],[w21,w260,w1,w37,w2],[w21,w23,w17,w0,w2],[w167,w1,w4,w0,w13],[w5,w167,w1,w4,w0],[w168,w12,w1,w4,w0],[w24,w168,w1,w4,w0],[w40,w64,w1,w0,w2],[w64,w1,w42,w0,w2],[w64,w1,w4,w33,w2],[w66,w1,w4,w11,w2],[w66,w1,w7,w0,w13],[w66,w1,w39,w0,w2],[w66,w1,w43,w0,w2],[w66,w1,w3,w33,w2],[w5,w66,w1,w7,w0],[w66,w1,w3,w11,w2],[w66,w1,w7,w11,w2],[w66,w1,w11,w2],[w5,w1,w278,w4,w0],[w1,w112,w4,w11,w2],[w1,w156,w4,w0,w13],[w31,w1,w4,w11,w13],[w1,w553,w4,w0,w2],[w5,w1,w156,w4,w0],[w31,w5,w1,w4,w11],[w1,w554,w4,w11,w2],[w9,w12,w42,w0,w2],[w145,w12,w3,w0,w2],[w24,w12,w4,w0,w16],[w24,w191,w3,w0,w2],[w24,w1,w4,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_16 : LevelN true s10_T 4 s10_d_4_16 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 68 [17686162845637898719,9191081563832411933,16581687999854943732,16111379132181443967,13194972069606849137,1223696928707440655,8139552209921504639,3097008396870587519,18118508822182326751,56046456085112605,8786628319245070815,17928673845804167647,16138400752708028445,6052681628983881857,11681757449057136991,14838261389386154463]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_17 : List (List Nat) := [[w441,w1,w3,w54,w2],[w12,w1,w204,w0,w16],[w1,w3,w129,w54,w2],[w217,w1,w3,w129,w2],[w40,w276,w1,w0,w2],[w40,w5,w1,w7,w0],[w40,w89,w3,w0,w2],[w40,w12,w1,w0,w16],[w1,w0,w129,w25,w2],[w9,w1,w0,w129,w2],[w1,w7,w0,w129,w2],[w23,w1,w0,w129,w2],[w190,w9,w1,w0,w2],[w190,w1,w7,w0,w2],[w555,w40,w1,w0,w2],[w40,w1,w7,w0,w13],[w40,w1,w39,w0,w2],[w1,w3,w556,w0,w2],[w40,w1,w0,w29,w2],[w18,w40,w1,w0,w2],[w40,w1,w0,w16,w2],[w40,w1,w0,w11,w2],[w40,w1,w0,w37,w2],[w1,w3,w0,w557,w2],[w65,w40,w1,w0,w2],[w40,w1,w27,w0,w2],[w40,w52,w3,w0,w2],[w40,w1,w131,w0,w2],[w8,w1,w54,w25,w2],[w190,w1,w54,w25,w2],[w1,w4,w54,w29,w2],[w1,w4,w0,w16,w54],[w1,w4,w54,w11,w2],[w23,w1,w4,w32,w54],[w30,w3,w0,w54,w2],[w30,w5,w12,w3,w0],[w18,w5,w1,w4,w0],[w5,w7,w47,w4,w0],[w45,w5,w7,w4,w0],[w5,w1,w4,w0,w11],[w8,w5,w1,w7,w0],[w5,w1,w27,w4,w0],[w89,w1,w7,w4,w0],[w89,w1,w39,w4,w0],[w9,w89,w1,w4,w0],[w89,w1,w3,w0,w26],[w8,w89,w1,w3,w0],[w12,w1,w4,w0,w183],[w30,w12,w3,w0,w13],[w89,w4,w0,w25,w2],[w9,w89,w4,w0,w2],[w8,w89,w3,w0,w2],[w12,w4,w0,w29,w13],[w191,w3,w0,w2,w13],[w12,w1,w4,w0,w16],[w227,w1,w3,w4,w0],[w9,w227,w1,w4,w0],[w1,w4,w0,w16,w86],[w12,w4,w0,w16,w221],[w300,w12,w4,w0,w16],[w12,w1,w0,w16,w26],[w8,w12,w1,w0,w16],[w12,w1,w0,w16,w285],[w108,w12,w1,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_17 : LevelN true s10_T 4 s10_d_4_17 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 27 [9180574104552233980,13547124506454662646,16210933423931592685,6913621355294358589,8032202871362035186,10192690682]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_18 : List (List Nat) := [[w9,w220,w1,w0,w2],[w9,w30,w12,w0,w2],[w12,w7,w71,w0,w2],[w8,w12,w1,w11,w2],[w220,w1,w7,w0,w2],[w30,w12,w7,w0,w2],[w1,w191,w7,w0,w2],[w23,w1,w191,w0,w2],[w23,w1,w144,w4,w0],[w23,w12,w52,w4,w0],[w342,w30,w12,w3,w0],[w343,w30,w12,w3,w0],[w8,w63,w3,w0,w2],[w142,w1,w4,w0,w13],[w8,w1,w43,w0,w13],[w24,w1,w4,w0,w183],[w24,w17,w3,w0,w13],[w5,w4,w0,w29,w13],[w18,w5,w4,w0,w13],[w5,w4,w0,w11,w13],[w85,w5,w7,w4,w0],[w8,w5,w7,w0,w13],[w55,w5,w7,w4,w0],[w18,w1,w4,w0,w13],[w166,w1,w7,w0,w13],[w442,w1,w7,w4,w0],[w17,w0,w25,w2,w13],[w8,w1,w25,w13,w20],[w8,w1,w0,w29,w13],[w8,w1,w0,w219,w2],[w1,w4,w0,w219,w20],[w1,w4,w0,w11,w13],[w14,w1,w4,w0,w219],[w55,w1,w4,w0,w29],[w335,w4,w0,w29,w13],[w336,w4,w0,w29,w13],[w1,w3,w4,w0,w62],[w9,w1,w4,w11,w13],[w9,w1,w4,w81,w13],[w9,w1,w4,w0,w62],[w1,w4,w0,w62,w2],[w18,w1,w4,w11,w13],[w18,w1,w4,w0,w62],[w1,w4,w0,w62,w13],[w1,w4,w0,w62],[w18,w1,w0,w26,w13],[w18,w8,w1,w0,w13],[w558,w1,w4,w0,w2],[w182,w8,w1,w0,w2],[w9,w55,w1,w26,w2],[w9,w17,w0,w2,w13],[w8,w1,w3,w11,w13],[w17,w7,w3,w0,w13],[w8,w1,w11,w2,w13],[w1,w4,w32,w11,w13],[w14,w1,w4,w11,w13],[w55,w1,w4,w11,w2],[w1,w316,w7,w0,w2],[w1,w4,w0,w443,w2],[w8,w85,w1,w0,w2],[w85,w1,w4,w32,w0],[w17,w7,w0,w2,w13],[w67,w1,w7,w0,w13],[w261,w1,w7,w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_18 : LevelN true s10_T 4 s10_d_4_18 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 58 [9194131619673768415,16111660608210812150,14823631116478315137,9358418581821096415,12670910534839646973,16075913263952416163,2297382893764341905,17635906551785000446,16093927679641731869,16281798941846926993,11033246651500564959,18267127481036804575,10511392862832146717,2160762311032044764,194109401]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_19 : List (List Nat) := [[w1,w7,w4,w97,w13],[w242,w1,w7,w4,w13],[w344,w1,w7,w4,w0],[w1,w7,w71,w0,w13],[w345,w1,w7,w0,w13],[w559,w1,w7,w4,w0],[w85,w1,w174,w4,w0],[w143,w7,w4,w0,w13],[w128,w7,w4,w0,w13],[w8,w1,w7,w11,w13],[w143,w4,w0,w11,w13],[w128,w4,w0,w11,w13],[w1,w72,w4,w11,w13],[w1,w0,w11,w26,w13],[w8,w1,w4,w11,w13],[w8,w1,w0,w11,w13],[w8,w1,w11,w13],[w1,w4,w222,w11,w13],[w55,w1,w4,w11,w13],[w1,w4,w0,w560,w13],[w1,w7,w4,w0,w62],[w1,w262,w7,w0,w13],[w69,w85,w1,w4,w0],[w8,w69,w1,w7,w13],[w1,w316,w7,w0,w13],[w8,w85,w1,w7,w0],[w1,w4,w0,w443,w13],[w8,w85,w1,w0,w13],[w85,w1,w4,w222,w0],[w1,w4,w209,w0,w13],[w210,w1,w4,w0,w13],[w8,w1,w7,w0,w13],[w30,w1,w7,w0,w13],[w17,w7,w4,w0,w13],[w116,w7,w4,w0,w13],[w8,w17,w7,w0,w13],[w1,w17,w7,w0,w13],[w17,w7,w0,w13],[w8,w116,w7,w0,w13],[w283,w1,w7,w0,w13],[w35,w17,w3,w0,w13],[w14,w1,w4,w37,w13],[w55,w1,w4,w37,w2],[w561,w1,w4,w0,w2],[w1,w4,w0,w562,w2],[w8,w1,w244,w0,w2],[w23,w17,w0,w2,w13],[w23,w1,w4,w223,w0],[w1,w4,w222,w120,w2],[w55,w1,w4,w120,w2],[w17,w39,w0,w2,w13],[w283,w1,w39,w0,w2],[w1,w0,w120,w26,w2],[w8,w1,w0,w120,w2],[w1,w563,w39,w0,w2],[w1,w4,w564,w0,w2],[w30,w1,w39,w0,w2],[w1,w17,w39,w0,w2],[w67,w1,w39,w0,w2],[w55,w1,w4,w444,w2],[w205,w17,w0,w2,w13],[w205,w1,w4,w223,w0],[w55,w30,w1,w3,w2],[w182,w55,w1,w26,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_19 : LevelN true s10_T 4 s10_d_4_19 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 62 [16134460097226067437,2297386317561855889,11664123052449298430,16103216341215485429,16129675042442899617,12258228234402592929,2161589143524474399,14828697694891007930,17883644542651949306,11664159163128171037,6875340722189966846,14564073442646826487,15644932955166144015,6985278595014369759,924943682704028127]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_20 : List (List Nat) := [[w105,w17,w0,w2,w13],[w286,w17,w0,w2,w13],[w215,w17,w3,w0,w13],[w301,w17,w3,w0,w13],[w87,w17,w3,w0,w2],[w17,w3,w0,w13,w20],[w14,w17,w3,w0,w13],[w55,w17,w3,w0,w2],[w8,w234,w3,w0,w2],[w8,w1,w27,w0,w13],[w170,w3,w0,w2,w13],[w14,w1,w4,w0,w62],[w14,w1,w4,w0,w565],[w106,w1,w4,w223,w0],[w566,w1,w4,w0,w13],[w346,w1,w42,w0,w2],[w346,w1,w4,w59,w2],[w194,w1,w192,w0,w2],[w24,w17,w192,w0,w2],[w347,w1,w43,w0,w2],[w142,w1,w42,w0,w2],[w145,w1,w43,w0,w2],[w445,w1,w43,w0,w2],[w194,w1,w43,w0,w2],[w24,w17,w43,w0,w2],[w142,w5,w1,w4,w0],[w5,w1,w43,w0,w26],[w8,w5,w1,w43,w0],[w1,w0,w348,w26,w2],[w8,w1,w0,w348,w2],[w142,w8,w1,w0,w2],[w30,w1,w43,w0,w2],[w1,w17,w43,w0,w2],[w67,w1,w43,w0,w2],[w347,w1,w3,w59,w2],[w184,w1,w193,w0,w2],[w24,w1,w193,w0,w16],[w446,w1,w42,w0,w2],[w184,w1,w42,w0,w2],[w24,w1,w42,w0,w16],[w5,w1,w7,w42,w0],[w5,w42,w0,w25,w2],[w9,w5,w42,w0,w2],[w145,w5,w3,w0,w2],[w14,w5,w3,w42,w0],[w1,w0,w25,w349,w2],[w1,w42,w0,w29,w2],[w18,w1,w42,w0,w2],[w1,w42,w0,w16,w2],[w9,w1,w0,w349,w2],[w9,w145,w1,w0,w2],[w1,w42,w0,w11,w2],[w145,w1,w7,w0,w2],[w1,w42,w0,w37,w2],[w65,w1,w42,w0,w2],[w1,w4,w0,w59,w16],[w142,w145,w1,w0,w2],[w1,w4,w59,w11,w2],[w1,w4,w59,w37,w2],[w17,w3,w0,w59,w2],[w8,w1,w0,w447,w2],[w24,w17,w0,w25,w2],[w24,w1,w4,w0,w62],[w1,w4,w0,w16,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_20 : LevelN true s10_T 4 s10_d_4_20 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 30 [3106910549890168495,8860655499384754655,15915037048951779807,14419951726214454780,17402436086293889503,12816989581553138461,2159108646448787688,188145231585147]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_21 : List (List Nat) := [[w24,w1,w0,w16,w26],[w24,w8,w1,w0,w16],[w24,w1,w0,w16,w285],[w24,w108,w1,w0,w16],[w9,w1,w0,w448,w2],[w24,w9,w17,w0,w2],[w24,w8,w1,w11,w2],[w194,w1,w7,w0,w2],[w24,w17,w7,w0,w2],[w194,w23,w1,w0,w2],[w24,w23,w17,w0,w2],[w24,w63,w3,w0,w2],[w63,w17,w3,w0,w2],[w24,w105,w17,w0,w2],[w24,w286,w17,w0,w2],[w24,w170,w3,w0,w2],[w5,w7,w4,w0,w117],[w277,w1,w4,w33,w2],[w287,w1,w3,w33,w2],[w5,w287,w1,w7,w0],[w567,w1,w3,w4,w2],[w157,w5,w1,w4,w11],[w18,w5,w1,w4,w33],[w8,w5,w1,w7,w33],[w166,w1,w3,w33,w2],[w8,w1,w33,w25,w2],[w1,w4,w0,w33,w29],[w9,w1,w33,w26,w2],[w9,w8,w1,w33,w2],[w18,w1,w4,w33,w2],[w1,w4,w16,w33,w2],[w8,w1,w7,w33,w2],[w1,w4,w37,w33,w2],[w8,w23,w1,w33,w2],[w165,w1,w4,w33,w2],[w30,w3,w0,w33,w2],[w1,w17,w3,w33,w2],[w65,w1,w4,w33,w2],[w67,w1,w3,w33,w2],[w5,w48,w7,w4,w0],[w56,w5,w1,w4,w11],[w449,w5,w1,w7,w0],[w18,w5,w88,w1,w4],[w5,w1,w230,w4,w0],[w8,w5,w88,w1,w7],[w450,w1,w7,w4,w0],[w5,w7,w178,w4,w0],[w5,w3,w288,w0,w2],[w302,w5,w7,w4,w0],[w166,w5,w1,w7,w0],[w8,w5,w1,w25,w20],[w8,w5,w1,w0,w29],[w5,w4,w0,w29,w451],[w452,w5,w4,w0,w29],[w9,w5,w1,w4,w11],[w9,w5,w1,w4,w81],[w18,w115,w1,w4,w0],[w18,w5,w175,w4,w0],[w18,w5,w224,w4,w0],[w18,w5,w1,w4,w11],[w18,w5,w1,w0,w26],[w18,w8,w5,w1,w0],[w9,w30,w5,w0,w2],[w5,w3,w71,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_21 : LevelN true s10_T 4 s10_d_4_21 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 71 [18136522748245348831,16126015853293443869,2161078970682834672,18280638563387056011,12817069651412385549,5412746218009337342,17348393509240287711,16072254094355462941,16084029234311197489,2158281810702627777,6637730596883689292,2158156208441508319,18325673567523020620,17329688767078820893,18396931763522731037,2158229037178605536,2159970661265219468,10013049087479373740,66798598510542351]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_22 : List (List Nat) := [[w5,w7,w3,w71,w0],[w8,w5,w1,w3,w11],[w5,w7,w71,w0,w2],[w8,w5,w1,w11,w2],[w5,w1,w4,w32,w11],[w14,w5,w1,w4,w11],[w30,w5,w7,w0,w2],[w303,w5,w7,w4,w0],[w67,w5,w1,w7,w0],[w5,w101,w7,w4,w0],[w5,w1,w243,w4,w0],[w5,w1,w7,w154,w0],[w5,w257,w47,w4,w0],[w5,w261,w1,w7,w0],[w5,w1,w7,w4,w97],[w5,w242,w1,w7,w4],[w5,w132,w47,w4,w0],[w45,w5,w47,w4,w0],[w5,w47,w4,w0,w11],[w18,w5,w47,w4,w0],[w5,w7,w453,w4,w0],[w196,w5,w7,w4,w0],[w5,w7,w47,w0,w26],[w8,w5,w7,w47,w0],[w5,w1,w7,w71,w0],[w45,w344,w7,w4,w0],[w5,w344,w7,w4,w0],[w45,w5,w7,w454,w0],[w45,w5,w7,w71,w0],[w5,w7,w71,w4,w0],[w5,w7,w71,w0],[w5,w7,w4,w0,w246],[w45,w5,w4,w0,w11],[w18,w45,w5,w4,w0],[w45,w5,w7,w0,w26],[w8,w45,w5,w7,w0],[w5,w7,w326,w4,w0],[w455,w5,w7,w4,w0],[w1,w7,w456,w4,w0],[w5,w7,w457,w4,w0],[w458,w5,w7,w4,w0],[w345,w5,w1,w7,w0],[w8,w5,w1,w7,w11],[w5,w4,w0,w11,w176],[w197,w5,w4,w0,w11],[w5,w1,w72,w4,w11],[w5,w1,w0,w11,w26],[w8,w5,w1,w4,w11],[w8,w5,w1,w0,w11],[w8,w5,w1,w11],[w115,w1,w7,w4,w0],[w5,w175,w7,w4,w0],[w5,w224,w7,w4,w0],[w5,w459,w7,w4,w0],[w5,w460,w7,w4,w0],[w5,w1,w262,w7,w0],[w8,w69,w5,w1,w7],[w5,w7,w4,w124,w0],[w304,w5,w7,w4,w0],[w5,w1,w4,w209,w0],[w210,w5,w1,w4,w0],[w30,w5,w1,w7,w0],[w30,w5,w7,w0],[w98,w8,w5,w7,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_22 : LevelN true s10_T 4 s10_d_4_22 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 95 [16121195075391517599,2879420703719682753,2160815085658685919,13969984852221616108,18166947165943045631,3251029036534462895,16135653220552987103,2158862353395741649,15122926049212620653,5556871095526432243,15623514242072302047,13578183529482642942,13627321627768069624,2160832681118398895,1138545518886117245,2297117086829583870,17321371150648812535,16077320640178140957,2294616950919787233,11249426522085072382,17645630234243097055,14902938799285679389,17924343022381646072,17302683502318189853,3613]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_23 : List (List Nat) := [[w5,w1,w17,w7,w0],[w19,w8,w5,w7,w0],[w14,w5,w1,w4,w37],[w5,w1,w272,w4,w0],[w30,w5,w3,w0,w461],[w30,w5,w462,w3,w0],[w30,w5,w3,w0,w20],[w14,w30,w5,w3,w0],[w5,w1,w27,w0,w26],[w8,w5,w1,w27,w0],[w5,w3,w289,w0,w2],[w162,w1,w144,w4,w0],[w5,w27,w350,w4,w0],[w463,w5,w27,w4,w0],[w195,w5,w3,w0,w2],[w206,w5,w3,w0,w2],[w18,w5,w48,w4,w0],[w14,w206,w5,w3,w0],[w1,w7,w288,w0,w2],[w1,w464,w7,w4,w0],[w1,w17,w25,w2,w20],[w1,w17,w0,w29,w2],[w8,w1,w29,w2,w20],[w8,w1,w11,w2,w20],[w8,w1,w11,w2],[w8,w1,w29,w11,w2],[w57,w1,w4,w0,w29],[w14,w1,w4,w29,w20],[w14,w1,w4,w11,w2],[w1,w568,w4,w0,w2],[w1,w48,w4,w0,w29],[w14,w1,w4,w29,w11],[w569,w1,w0,w29,w2],[w1,w4,w97,w29,w2],[w1,w401,w0,w29,w2],[w1,w91,w4,w11,w2],[w263,w1,w7,w0,w2],[w136,w115,w1,w4,w0],[w1,w7,w4,w0,w221],[w1,w4,w16,w11,w2],[w108,w1,w7,w0,w2],[w45,w1,w4,w0,w16],[w1,w233,w3,w0,w2],[w9,w1,w71,w0,w2],[w9,w8,w1,w11,w2],[w9,w305,w1,w0,w2],[w9,w8,w1,w81,w2],[w1,w351,w0,w16,w2],[w570,w1,w4,w0,w2],[w134,w108,w1,w0,w2],[w1,w4,w0,w16,w135],[w9,w8,w1,w0,w135],[w321,w9,w1,w0,w2],[w150,w1,w4,w0,w86],[w9,w8,w1,w0,w86],[w321,w9,w1,w0,w86],[w109,w115,w1,w4,w0],[w102,w115,w1,w4,w0],[w18,w263,w1,w0,w2],[w18,w1,w4,w0,w186],[w9,w115,w1,w4,w571],[w224,w1,w4,w0,w16],[w9,w245,w1,w0,w2],[w1,w4,w0,w572,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_23 : LevelN true s10_T 4 s10_d_4_23 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 48 [2157381581025101327,13267033921282766638,1222920186315006431,15861112805680144863,2161378036822179743,13902772438738795100,18071835947887071711,2161586487152218081,16126702100064362380,17495325528265980385,16076669226783325725,2529]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_24 : List (List Nat) := [[w108,w18,w1,w0,w2],[w18,w1,w4,w0,w221],[w1,w175,w4,w11,w2],[w18,w245,w1,w0,w2],[w18,w8,w1,w11,w2],[w18,w30,w1,w0,w2],[w18,w1,w17,w0,w2],[w9,w573,w1,w0,w2],[w9,w574,w1,w0,w2],[w9,w1,w315,w0,w2],[w9,w1,w233,w0,w2],[w1,w315,w0,w16,w2],[w300,w108,w1,w0,w2],[w30,w1,w0,w16,w2],[w1,w17,w0,w16,w2],[w399,w1,w0,w16,w2],[w1,w233,w0,w16,w2],[w14,w1,w4,w16,w20],[w74,w1,w4,w0,w16],[w78,w1,w4,w0,w16],[w9,w87,w4,w0,w2],[w9,w138,w4,w0,w2],[w9,w8,w1,w225,w2],[w180,w8,w1,w0,w2],[w9,w8,w1,w83,w2],[w9,w8,w87,w0,w2],[w9,w8,w138,w0,w2],[w9,w264,w1,w0,w2],[w9,w206,w1,w0,w2],[w17,w3,w47,w0,w2],[w1,w3,w0,w208,w2],[w45,w17,w3,w0,w2],[w305,w1,w7,w0,w2],[w1,w4,w81,w11,w2],[w35,w8,w1,w11,w2],[w8,w1,w27,w11,w2],[w94,w8,w1,w11,w2],[w8,w1,w7,w11,w2],[w1,w17,w3,w11,w2],[w102,w8,w1,w11,w2],[w8,w1,w352,w11,w2],[w67,w1,w3,w11,w2],[w8,w1,w7,w0,w290],[w281,w1,w7,w0,w2],[w261,w1,w0,w11,w2],[w8,w1,w7,w97,w2],[w1,w47,w4,w97,w2],[w281,w1,w7,w97,w2],[w575,w1,w4,w0,w2],[w8,w132,w1,w11,w2],[w408,w1,w7,w0,w2],[w196,w1,w4,w11,w2],[w8,w1,w47,w11,w2],[w196,w1,w7,w26,w2],[w17,w7,w47,w0,w2],[w1,w7,w71,w257,w0],[w1,w71,w0,w11,w2],[w18,w1,w71,w0,w2],[w1,w7,w0,w208,w2],[w267,w1,w7,w0,w2],[w1,w4,w246,w11,w2],[w8,w45,w1,w11,w2],[w1,w7,w402,w0,w2],[w409,w1,w7,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_24 : LevelN true s10_T 4 s10_d_4_24 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 64 [16112786490917446111,13905056936943811809,17493812600266159967,16275933315721191280,14636127600715374077,16275982651504058156,16276006982884335097,9222279090948487167,1089296904892653043,16281024884151024047,18362881156970631647,16275812369458740509,7862718571504016892,4548064425157720191,2159685063004780671,69397977882509]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_25 : List (List Nat) := [[w45,w17,w7,w0,w2],[w8,w1,w7,w291,w2],[w8,w104,w1,w11,w2],[w8,w1,w7,w465,w2],[w8,w1,w122,w11,w2],[w8,w147,w1,w11,w2],[w1,w7,w403,w0,w2],[w466,w1,w7,w0,w2],[w1,w17,w7,w11,w2],[w467,w8,w1,w11,w2],[w8,w1,w353,w11,w2],[w306,w8,w1,w11,w2],[w8,w1,w468,w11,w2],[w67,w1,w7,w11,w2],[w466,w1,w0,w11,w2],[w231,w1,w4,w0,w11],[w8,w143,w1,w11,w2],[w8,w1,w11,w176,w2],[w1,w282,w0,w11,w2],[w197,w8,w1,w11,w2],[w8,w128,w1,w11,w2],[w1,w4,w124,w11,w2],[w177,w1,w4,w11,w2],[w30,w1,w0,w11,w2],[w14,w1,w11,w26,w2],[w1,w17,w4,w11,w2],[w110,w1,w4,w11,w2],[w1,w4,w99,w11,w2],[w8,w1,w354,w11,w2],[w8,w1,w51,w11,w2],[w41,w8,w1,w11,w2],[w1,w17,w0,w11,w2],[w8,w14,w1,w11,w2],[w98,w8,w1,w11,w2],[w8,w1,w17,w11,w2],[w1,w17,w11,w2],[w19,w8,w1,w11,w2],[w8,w116,w1,w11,w2],[w8,w1,w576,w11,w2],[w110,w8,w1,w11,w2],[w8,w1,w11,w2,w155],[w139,w8,w1,w11,w2],[w8,w1,w99,w11,w2],[w1,w4,w83,w11,w2],[w1,w4,w117,w11,w2],[w67,w1,w4,w11,w2],[w67,w1,w11,w2],[w469,w1,w4,w11,w2],[w1,w48,w4,w11,w2],[w1,w226,w4,w11,w2],[w245,w1,w7,w0,w2],[w404,w1,w7,w0,w2],[w1,w7,w577,w0,w2],[w69,w1,w17,w7,w2],[w1,w7,w4,w470,w0],[w342,w30,w1,w7,w0],[w343,w30,w1,w7,w0],[w284,w1,w4,w0,w2],[w248,w1,w7,w4,w0],[w87,w7,w4,w0,w2],[w138,w7,w4,w0,w2],[w41,w1,w7,w0,w99],[w8,w1,w7,w83,w2],[w8,w1,w7,w0,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_25 : LevelN true s10_T 4 s10_d_4_25 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 98 [15122959504177493519,16797851504829472250,18438264017768542687,17428778954072907575,16090144255528345079,2160023436550600689,17906184059626839997,16131082403947973418,12460648703839629841,8645521489471254444,5462617809986117451,14347894888099421680,17428894402801612207,5340699546060987902,17428824034043289516,7646543246769397242,18010140230299857375,207164612130319901,2318774377807224304,5777538055425688287,18109500957207626463,16120949306396991533,4476003817704651969,6605269785879306719,16077271017134485983]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_26 : List (List Nat) := [[w8,w1,w7,w0,w247],[w8,w317,w1,w0,w2],[w8,w284,w1,w0,w2],[w317,w1,w17,w0,w2],[w284,w1,w17,w0,w2],[w8,w1,w7,w0,w320],[w8,w248,w1,w7,w0],[w8,w410,w7,w0,w2],[w8,w411,w7,w0,w2],[w8,w87,w7,w0,w2],[w8,w138,w7,w0,w2],[w8,w198,w7,w0,w2],[w8,w118,w7,w0,w2],[w8,w1,w578,w0,w2],[w139,w1,w7,w0,w99],[w1,w7,w289,w0,w2],[w1,w170,w7,w0,w2],[w264,w1,w7,w0,w2],[w1,w579,w7,w0,w2],[w137,w52,w7,w0,w2],[w195,w1,w7,w0,w2],[w195,w101,w7,w0,w2],[w206,w1,w7,w0,w2],[w1,w3,w0,w407,w2],[w1,w4,w0,w37,w86],[w1,w580,w0,w37,w2],[w471,w260,w1,w0,w2],[w1,w17,w0,w37,w2],[w8,w14,w1,w37,w2],[w1,w398,w0,w37,w2],[w260,w14,w1,w37,w2],[w260,w18,w1,w0,w2],[w8,w355,w1,w0,w2],[w355,w1,w17,w0,w2],[w355,w1,w0,w2],[w8,w23,w198,w0,w2],[w8,w23,w118,w0,w2],[w23,w1,w170,w0,w2],[w23,w137,w52,w0,w2],[w581,w1,w4,w0,w2],[w30,w1,w405,w0,w2],[w30,w1,w582,w0,w2],[w30,w1,w3,w96,w2],[w30,w74,w3,w0,w2],[w30,w57,w3,w0,w2],[w30,w1,w27,w0,w2],[w583,w1,w3,w0,w2],[w584,w1,w3,w0,w2],[w229,w1,w4,w0,w2],[w41,w105,w1,w0,w2],[w17,w3,w148,w0,w2],[w265,w17,w3,w0,w2],[w1,w17,w77,w0,w2],[w356,w87,w4,w0,w2],[w137,w118,w3,w0,w2],[w8,w1,w327,w0,w2],[w180,w8,w1,w83,w2],[w8,w1,w585,w0,w2],[w586,w1,w3,w0,w2],[w138,w17,w3,w0,w2],[w1,w17,w357,w0,w2],[w139,w105,w1,w0,w2],[w8,w229,w1,w0,w2],[w8,w1,w318,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_26 : LevelN true s10_T 4 s10_d_4_26 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 37 [17775549597003739615,16068894047755823645,3310430359759222257,3310216292212072224,207122830716952400,16135304544973174006,626015130928286433,7934768468958973424,1013248959]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_27 : List (List Nat) := [[w229,w1,w17,w0,w2],[w301,w105,w1,w0,w2],[w1,w17,w400,w0,w2],[w1,w17,w318,w0,w2],[w1,w17,w27,w0,w2],[w17,w48,w3,w0,w2],[w78,w17,w3,w0,w2],[w8,w1,w240,w0,w2],[w19,w198,w3,w0,w2],[w19,w1,w251,w0,w2],[w8,w1,w587,w0,w2],[w102,w118,w3,w0,w2],[w8,w356,w1,w0,w2],[w87,w3,w0,w2,w155],[w8,w356,w87,w0,w2],[w1,w3,w0,w588,w2],[w110,w118,w3,w0,w2],[w8,w118,w3,w589,w2],[w8,w187,w1,w0,w2],[w8,w358,w1,w0,w2],[w1,w4,w0,w590,w2],[w87,w3,w0,w83,w2],[w591,w202,w1,w4,w2],[w592,w202,w1,w4,w2],[w264,w1,w27,w0,w2],[w1,w27,w406,w0,w2],[w593,w52,w3,w0,w2],[w18,w202,w1,w4,w2],[w106,w202,w1,w4,w2],[w469,w14,w1,w4,w2],[w594,w14,w1,w4,w2],[w18,w1,w258,w0,w2],[w595,w3,w4,w0,w2],[w1,w596,w4,w0,w2],[w1,w48,w597,w4,w0],[w18,w206,w1,w0,w2],[w14,w1,w4,w16,w11],[w18,w87,w4,w0,w2],[w18,w138,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_27 : LevelN true s10_T 4 s10_d_4_27 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 16 [16076476227594084156,13903652046682060802,9087693464047319071,13133472595839]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := ((((s10_d_4_0 ++ (s10_d_4_1 ++ s10_d_4_2)) ++ ((s10_d_4_3 ++ s10_d_4_4) ++ (s10_d_4_5 ++ s10_d_4_6))) ++ ((s10_d_4_7 ++ (s10_d_4_8 ++ s10_d_4_9)) ++ ((s10_d_4_10 ++ s10_d_4_11) ++ (s10_d_4_12 ++ s10_d_4_13)))) ++ (((s10_d_4_14 ++ (s10_d_4_15 ++ s10_d_4_16)) ++ ((s10_d_4_17 ++ s10_d_4_18) ++ (s10_d_4_19 ++ s10_d_4_20))) ++ ((s10_d_4_21 ++ (s10_d_4_22 ++ s10_d_4_23)) ++ ((s10_d_4_24 ++ s10_d_4_25) ++ (s10_d_4_26 ++ s10_d_4_27)))))
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_4_0 (LevelN_append s10_l_4_1 s10_l_4_2)) (LevelN_append (LevelN_append s10_l_4_3 s10_l_4_4) (LevelN_append s10_l_4_5 s10_l_4_6))) (LevelN_append (LevelN_append s10_l_4_7 (LevelN_append s10_l_4_8 s10_l_4_9)) (LevelN_append (LevelN_append s10_l_4_10 s10_l_4_11) (LevelN_append s10_l_4_12 s10_l_4_13)))) (LevelN_append (LevelN_append (LevelN_append s10_l_4_14 (LevelN_append s10_l_4_15 s10_l_4_16)) (LevelN_append (LevelN_append s10_l_4_17 s10_l_4_18) (LevelN_append s10_l_4_19 s10_l_4_20))) (LevelN_append (LevelN_append s10_l_4_21 (LevelN_append s10_l_4_22 s10_l_4_23)) (LevelN_append (LevelN_append s10_l_4_24 s10_l_4_25) (LevelN_append s10_l_4_26 s10_l_4_27)))))
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 1767 = s10_d_4.length := by decide +kernel
def s10_d_5_0 : List (List Nat) := [[w50,w1,w4,w0,w82,w2],[w50,w90,w1,w4,w0,w2],[w8,w50,w38,w1,w0,w2],[w179,w38,w1,w3,w0,w2],[w76,w1,w3,w0,w82,w2],[w76,w472,w1,w3,w0,w2],[w76,w1,w3,w0,w2,w119],[w76,w90,w1,w3,w0,w2],[w1,w3,w0,w598,w2],[w179,w1,w3,w0,w2],[w76,w1,w3,w0,w15,w2],[w31,w76,w1,w3,w0,w2],[w76,w1,w3,w0,w2,w13],[w5,w76,w1,w3,w0,w2],[w9,w76,w1,w0,w2],[w76,w1,w7,w0,w2],[w76,w1,w3,w32,w0,w2],[w76,w1,w3,w0,w2,w20],[w61,w76,w1,w3,w0,w2],[w14,w76,w1,w3,w0,w2],[w6,w1,w3,w0,w82,w2],[w9,w1,w4,w0,w82,w2],[w9,w1,w4,w82,w2],[w109,w1,w4,w0,w82,w2],[w1,w7,w4,w0,w82,w2],[w8,w1,w3,w0,w82,w2],[w179,w1,w3,w0,w82,w2],[w1,w3,w4,w82,w2,w20],[w61,w1,w3,w4,w82,w2],[w1,w3,w4,w0,w599,w2],[w600,w1,w3,w4,w0,w2],[w1,w3,w351,w0,w2],[w1,w3,w4,w0,w473,w2],[w134,w8,w1,w3,w0,w2],[w601,w38,w1,w3,w0,w2],[w261,w1,w3,w0,w2],[w1,w3,w4,w0,w97,w2],[w1,w3,w4,w97,w2],[w8,w132,w1,w3,w0,w2],[w6,w1,w3,w0,w2,w119],[w9,w1,w4,w0,w2,w119],[w1,w7,w4,w0,w119],[w1,w39,w4,w0,w2],[w8,w1,w3,w0,w2,w119],[w14,w1,w3,w4,w0,w119],[w602,w1,w3,w4,w0,w2],[w1,w43,w4,w0,w2],[w1,w3,w603,w0,w2],[w1,w3,w4,w0,w604,w2],[w474,w8,w1,w3,w0,w2],[w104,w90,w1,w4,w0,w2],[w1,w3,w4,w0,w605,w2],[w6,w90,w1,w3,w0,w2],[w9,w90,w1,w4,w0,w2],[w90,w1,w7,w4,w0,w2],[w90,w1,w7,w4,w0],[w8,w90,w1,w3,w0,w2],[w90,w1,w3,w4,w0,w20],[w14,w90,w1,w3,w4,w0],[w125,w6,w38,w1,w0,w2],[w38,w1,w3,w0,w10,w2],[w19,w38,w1,w3,w0,w2],[w6,w31,w38,w3,w0,w2],[w6,w5,w38,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 264 [1963573037178975575,12804219408587174704,3129117918814835785,21808827568504902,7789820925813210099,3676092883714133340,4651377495494312368,3736861855693426928,11265491623201413973,1945571834159089423,5928528571116753142,5279966169501234789,10095754761110559590,11151395584017162822,12912097350195878084,1982493985651880368,4403206788946703119,6140409762061472527,5999278709803585307,17440107598294848611,17416322830547749633,4048463588442246913,14582374134434498097,105848835]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := [[w9,w6,w38,w1,w0,w2],[w6,w38,w1,w7,w0,w2],[w38,w66,w1,w3,w0,w2],[w38,w1,w7,w4,w0,w13],[w5,w38,w1,w7,w4,w0],[w38,w1,w91,w4,w0,w2],[w38,w1,w4,w0,w16,w2],[w9,w8,w38,w1,w0,w2],[w38,w1,w47,w4,w0,w2],[w38,w1,w4,w0,w11,w2],[w8,w38,w1,w7,w0,w2],[w38,w268,w1,w3,w0,w2],[w268,w1,w3,w0,w2],[w38,w1,w17,w3,w0,w2],[w102,w8,w38,w1,w0,w2],[w1,w3,w4,w0,w606,w2],[w67,w38,w1,w3,w0,w2],[w607,w1,w3,w4,w0,w2],[w608,w1,w3,w4,w0,w2],[w38,w52,w3,w4,w0,w2],[w38,w1,w3,w154,w0,w2],[w609,w1,w3,w4,w0,w2],[w38,w48,w3,w4,w0,w2],[w9,w1,w4,w0,w213,w2],[w9,w1,w4,w213,w2],[w1,w7,w4,w0,w213,w2],[w8,w1,w3,w0,w213,w2],[w1,w3,w4,w0,w610,w2],[w1,w3,w4,w0,w135],[w1,w3,w4,w0,w86,w2],[w1,w3,w4,w0,w86],[w109,w6,w1,w3,w0,w2],[w109,w8,w1,w3,w0,w2],[w1,w3,w4,w0,w291,w2],[w104,w6,w1,w3,w0,w2],[w8,w104,w1,w3,w0,w2],[w9,w1,w4,w0,w2,w249],[w8,w1,w3,w0,w2,w249],[w1,w3,w4,w32,w0,w249],[w611,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w612,w2],[w359,w6,w1,w3,w0,w2],[w359,w8,w1,w3,w0,w2],[w322,w1,w3,w0,w2],[w1,w3,w4,w0,w613,w2],[w9,w1,w146,w4,w0,w2],[w1,w146,w7,w4,w0,w2],[w1,w146,w7,w4,w0],[w8,w1,w146,w3,w0,w2],[w1,w146,w3,w4,w32,w0],[w61,w1,w146,w3,w4,w0],[w50,w6,w149,w1,w0,w2],[w50,w1,w3,w0,w10,w2],[w19,w50,w1,w3,w0,w2],[w50,w6,w31,w3,w0,w2],[w50,w6,w5,w3,w0,w2],[w9,w50,w6,w1,w0,w2],[w50,w6,w1,w7,w0,w2],[w50,w66,w1,w3,w0,w2],[w50,w1,w7,w4,w0,w13],[w50,w5,w1,w7,w4,w0],[w50,w1,w4,w0,w16,w2],[w9,w8,w50,w1,w0,w2],[w50,w1,w4,w0,w11,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 214 [18428818711466430267,13165651502262394656,17494038192195950010,7710441602305690427,1134041014952992651,3400485822388970484,3745189945343747064,5066924052095511356,3394400672190919417,17416837233397551929,6070601073196851111,15298973242798400979,18162765925394535221,6986278551772258215,17344426430921670483,18184157835746816128,1006404178890981437,972622790487588789,8589302802048307423,3980905643264145237,51211214146385983,3350522773648605040,17426674907646743125,10215191442]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2 : List (List Nat) := [[w8,w50,w1,w7,w0,w2],[w50,w1,w17,w3,w0,w2],[w67,w50,w1,w3,w0,w2],[w50,w52,w3,w4,w0,w2],[w50,w1,w3,w154,w0,w2],[w50,w48,w3,w4,w0,w2],[w34,w1,w3,w0,w10,w2],[w6,w1,w3,w0,w80,w2],[w6,w1,w3,w0,w2,w111],[w6,w92,w1,w3,w0,w2],[w6,w5,w34,w3,w0,w2],[w9,w6,w34,w1,w0,w2],[w6,w34,w1,w7,w0,w2],[w6,w1,w3,w0,w10,w2],[w1,w3,w0,w10,w2],[w19,w1,w3,w0,w2],[w6,w1,w3,w0,w2,w44],[w6,w1,w46,w3,w0,w2],[w6,w1,w3,w0,w15,w2],[w6,w12,w3,w0,w2],[w6,w1,w3,w0,w2,w13],[w6,w5,w1,w3,w0,w2],[w6,w5,w3,w0,w2],[w9,w6,w1,w0,w2],[w6,w1,w7,w0,w2],[w6,w1,w3,w0,w2,w20],[w14,w6,w1,w3,w0,w2],[w12,w3,w4,w0,w80,w2],[w5,w3,w4,w0,w80,w2],[w9,w1,w4,w0,w80,w2],[w1,w7,w4,w0,w80,w2],[w8,w1,w3,w0,w80,w2],[w8,w1,w3,w80,w2],[w19,w1,w3,w0,w80,w2],[w1,w3,w4,w0,w614,w2],[w615,w1,w3,w4,w0,w2],[w1,w3,w28,w0,w2],[w1,w3,w4,w0,w247,w2],[w98,w5,w3,w4,w0,w2],[w98,w9,w1,w4,w0,w2],[w98,w1,w7,w4,w0,w2],[w616,w34,w1,w4,w0,w2],[w40,w1,w3,w0,w2],[w1,w3,w4,w0,w617,w2],[w9,w360,w1,w4,w0,w2],[w360,w1,w7,w4,w0,w2],[w34,w1,w7,w4,w0,w111],[w34,w1,w292,w4,w0,w2],[w9,w1,w4,w0,w2,w111],[w1,w7,w4,w0,w111],[w1,w292,w4,w0,w2],[w8,w1,w3,w0,w2,w111],[w14,w1,w3,w4,w0,w111],[w618,w1,w3,w4,w0,w2],[w1,w619,w4,w0,w2],[w1,w3,w42,w0,w2],[w1,w3,w4,w0,w620,w2],[w475,w9,w1,w4,w0,w2],[w92,w34,w1,w7,w4,w0],[w1,w3,w4,w0,w621,w2],[w9,w92,w1,w4,w0,w2],[w92,w1,w7,w4,w0,w2],[w92,w1,w7,w4,w0],[w8,w92,w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_2 : LevelN true s10_T 5 s10_d_5_2 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 279 [9509441189212059663,10661252730501960693,8866566589591828038,16092593880962107634,7059479609628751200,4255509822044071483,5196937660860594991,3155962494972652361,2234618984927734047,1114555472585860198,3395991956037804281,2450795059011057249,13095393643684577115,59375620953448949,17946628167686142031,18090855235703472291,17294344973540536082,9363015563740377761,16570292100526766911,17690384780933259021,9286188539731676952,3110015228217549895,17561542596936231231,15568377117322164194,10245578358889771551,2262561730653356255,5712331741707171660,17705256937745761018,9610927483284328389,18052460250096699064,17416918857185958836,10306084087772113165,2766366123923514675,812410813671096184,7748371729117402099,13240469714642099029,11617343966709]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_3 : List (List Nat) := [[w92,w1,w3,w4,w0,w20],[w14,w92,w1,w3,w4,w0],[w64,w34,w1,w4,w0,w2],[w9,w34,w12,w4,w0,w2],[w34,w12,w7,w4,w0,w2],[w8,w34,w12,w3,w0,w2],[w34,w1,w7,w4,w0,w13],[w34,w1,w39,w4,w0,w2],[w5,w34,w1,w7,w4,w0],[w9,w5,w34,w4,w0,w2],[w5,w34,w7,w4,w0,w2],[w5,w34,w7,w4,w0],[w8,w5,w34,w3,w0,w2],[w5,w34,w3,w4,w0,w20],[w14,w5,w34,w3,w4,w0],[w18,w34,w1,w4,w0,w2],[w34,w1,w4,w0,w16,w2],[w9,w8,w34,w1,w0,w2],[w1,w7,w412,w4,w0,w2],[w413,w1,w7,w4,w0,w2],[w34,w1,w4,w0,w11,w2],[w8,w34,w1,w7,w0,w2],[w34,w1,w17,w3,w0,w2],[w1,w3,w4,w0,w622,w2],[w65,w34,w1,w4,w0,w2],[w623,w1,w3,w4,w0,w2],[w57,w34,w3,w4,w0,w2],[w34,w1,w27,w4,w0,w2],[w624,w1,w3,w4,w0,w2],[w34,w52,w3,w4,w0,w2],[w34,w1,w131,w4,w0,w2],[w625,w1,w3,w4,w0,w2],[w151,w1,w22,w0,w2],[w323,w1,w3,w0,w2],[w1,w3,w22,w0,w100],[w53,w1,w3,w22,w0,w2],[w53,w1,w3,w22,w0],[w60,w3,w22,w0,w2,w13],[w60,w1,w7,w22,w0,w2],[w12,w3,w22,w0,w15,w2],[w5,w3,w22,w0,w15,w2],[w9,w1,w22,w0,w15,w2],[w1,w7,w22,w0,w15,w2],[w36,w1,w3,w0,w15,w2],[w36,w1,w3,w15,w2],[w19,w1,w3,w0,w15,w2],[w1,w3,w22,w0,w49,w2],[w56,w1,w3,w22,w0,w2],[w1,w3,w235,w0,w2],[w1,w3,w22,w0,w58,w2],[w21,w5,w3,w22,w0,w2],[w21,w9,w1,w22,w0,w2],[w21,w1,w7,w22,w0,w2],[w21,w36,w1,w3,w0,w2],[w64,w1,w22,w0,w2],[w1,w17,w3,w0,w2],[w1,w112,w3,w22,w0,w2],[w31,w3,w22,w0,w2,w13],[w24,w31,w3,w22,w0,w2],[w31,w1,w7,w22,w0,w2],[w36,w31,w1,w3,w2],[w236,w1,w3,w0,w2],[w1,w3,w22,w0,w54,w2],[w9,w12,w1,w22,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_3 : LevelN true s10_T 5 s10_d_5_3 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 288 [10444001414748247183,12751308378942972144,6412385979570346843,18068331730898713151,9286237773750033365,966292280208657918,10316073264365502047,17694497746970326005,11238593091383902162,1800067299484254040,11592152251074928459,13038641978790252016,7905120127341465823,1005586449328960436,32005906031206698,2767345874212955931,12211397308932028786,13543003637551933847,11035941204400934391,17838593257292527506,18039746589272104907,14817088832959987643,4255267287788904340,10694303158184443743,7625633068473907673,11383965779831421334,5408249323205032362,17561605387409581677,8716630076943723277,12745076150753407199,1989945179451219878,12804782334852923419,10838369750310536337,7913370020854116857,18232537909335228207,8011326438173163327,7188149190056947345,2809418725390788854,18234853821730492279,144]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_4 : List (List Nat) := [[w12,w1,w7,w22,w0,w2],[w36,w12,w1,w3,w0,w2],[w9,w1,w22,w0,w2,w13],[w1,w7,w22,w0,w13],[w1,w39,w22,w0,w2],[w36,w1,w3,w0,w2,w13],[w14,w1,w3,w22,w0,w13],[w55,w1,w3,w22,w0,w2],[w1,w43,w22,w0,w2],[w1,w3,w84,w0,w2],[w1,w3,w22,w0,w59,w2],[w24,w9,w1,w22,w0,w2],[w24,w36,w1,w3,w0,w2],[w1,w3,w22,w0,w33,w2],[w9,w5,w1,w22,w0,w2],[w5,w1,w7,w22,w0,w2],[w5,w1,w7,w22,w0],[w36,w5,w1,w3,w0,w2],[w5,w1,w3,w22,w0,w20],[w14,w5,w1,w3,w22,w0],[w9,w1,w91,w22,w0,w2],[w9,w150,w1,w22,w0,w2],[w18,w1,w22,w0,w2],[w9,w1,w22,w0,w2,w113],[w9,w1,w22,w0,w16,w2],[w1,w22,w0,w16,w2],[w9,w36,w1,w0,w2],[w9,w1,w22,w0,w2,w20],[w9,w14,w1,w22,w0,w2],[w1,w7,w47,w22,w0,w2],[w45,w1,w7,w22,w0,w2],[w1,w7,w22,w0,w11,w2],[w1,w22,w0,w11,w2],[w69,w1,w7,w22,w0,w2],[w36,w1,w7,w0,w2],[w1,w7,w22,w32,w0,w2],[w14,w1,w7,w22,w0,w2],[w19,w36,w1,w3,w0,w2],[w250,w36,w1,w0,w2],[w626,w36,w1,w3,w0,w2],[w415,w36,w1,w3,w0,w2],[w36,w1,w3,w0,w2,w20],[w36,w1,w3,w2,w20],[w61,w36,w1,w3,w2],[w36,w14,w1,w3,w0,w2],[w1,w3,w22,w0,w117,w2],[w65,w1,w22,w0,w2],[w309,w1,w3,w0,w2],[w57,w1,w3,w22,w0,w2],[w1,w27,w22,w0,w2],[w1,w52,w3,w22,w0,w2],[w52,w3,w22,w0,w2],[w101,w3,w22,w0,w2],[w1,w131,w22,w0,w2],[w1,w3,w627,w0,w2],[w14,w48,w3,w22,w0,w2],[w1,w48,w3,w22,w0,w2],[w48,w3,w22,w0,w2],[w14,w78,w3,w22,w0,w2],[w78,w3,w22,w0,w2],[w18,w14,w1,w22,w0,w2],[w9,w6,w1,w4,w10,w2],[w1,w3,w4,w10,w15,w2],[w31,w1,w3,w4,w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_4 : LevelN true s10_T 5 s10_d_5_4 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 440 [10325632416335901295,17613326375918296987,5740582915596352176,1016683591401669885,17009517105893982431,3002228323139386655,2428192604437270607,18162438610500415922,17832743941556053602,16076446357048134925,16076510425110242000,1004523689968791760,7417657274276044796,12295442313979428239,14048329430069235456,15634368544586137439,9870033243025235803,15928662471971950815,17941935968706571855,15186622496900178143,2165652792285655473,17495692002253085484,3188000922560159542,3183022450680061710,17428960361187417856,13763065967563185677,16069319144945803165,16203835949606615264,8570539073189057786,16050701193539804955,16000709933434655986,1004779598811947231,17356601040932233214,4543565514058698225,6264911684503400671,18293867762469818591,13244656416452109,6849395582246695082,1004332949412704479,1005112142899505935,16109378957768449855,17996118000084581104,11546963353920327437,13379928350151204617,1006853518911213048,2160290735391869887,16806583264869476864,18298370588678416802,12682613414076358157,7393021153405809345,16083191696794378137,2007776376735920129,13830799762713709339,12258398219450905699,12211397285564445161,11032444701309647255,17866517659078814025,7885036448323006491,7924073583785475967,62806472265224607,18077694610486719023,1004548939023089421,16095005933514584287,87202140460128]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_5 : List (List Nat) := [[w12,w3,w4,w0,w10,w2],[w5,w3,w4,w0,w10,w2],[w9,w1,w4,w0,w10,w2],[w9,w1,w4,w10,w2],[w1,w7,w4,w0,w10,w2],[w8,w1,w3,w0,w10,w2],[w8,w1,w3,w10,w2],[w1,w3,w28,w0,w10,w2],[w98,w1,w3,w0,w10,w2],[w1,w3,w51,w0,w10,w2],[w41,w1,w3,w0,w10,w2],[w1,w3,w4,w32,w10,w2],[w14,w1,w3,w4,w10,w2],[w1,w3,w4,w0,w126,w2],[w173,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w172,w2],[w19,w12,w3,w4,w0,w2],[w19,w5,w3,w4,w0,w2],[w19,w9,w1,w4,w0,w2],[w19,w1,w7,w4,w0,w2],[w253,w6,w1,w4,w0,w2],[w9,w6,w1,w68,w4,w2],[w1,w3,w4,w0,w293,w2],[w9,w103,w1,w4,w0,w2],[w103,w1,w7,w4,w0,w2],[w6,w5,w3,w4,w0,w44],[w6,w1,w70,w4,w0,w2],[w5,w1,w3,w4,w0,w44],[w9,w1,w4,w0,w2,w44],[w1,w70,w4,w0,w2],[w8,w1,w3,w0,w2,w44],[w237,w1,w3,w4,w0,w2],[w1,w252,w4,w0,w2],[w1,w3,w4,w0,w96,w2],[w1,w3,w4,w96,w2],[w130,w9,w1,w4,w0,w2],[w6,w5,w46,w3,w4,w0],[w1,w46,w3,w4,w0,w13],[w5,w1,w46,w3,w4,w0],[w40,w1,w46,w3,w0,w2],[w1,w3,w4,w0,w181,w2],[w9,w1,w46,w4,w0,w2],[w1,w46,w7,w4,w0,w2],[w8,w1,w46,w3,w0,w2],[w41,w1,w46,w3,w0,w2],[w151,w6,w1,w4,w0,w2],[w6,w1,w3,w4,w0,w100],[w6,w53,w1,w3,w4,w0],[w6,w64,w1,w4,w0,w2],[w6,w5,w12,w3,w4,w0],[w6,w40,w12,w3,w0,w2],[w9,w6,w12,w4,w0,w2],[w6,w12,w7,w4,w0,w2],[w6,w12,w3,w72,w0,w2],[w8,w6,w12,w3,w0,w2],[w6,w12,w3,w51,w0,w2],[w41,w6,w12,w3,w0,w2],[w6,w1,w7,w4,w0,w13],[w6,w1,w39,w4,w0,w2],[w6,w1,w43,w4,w0,w2],[w6,w5,w1,w7,w4,w0],[w103,w6,w5,w3,w0,w2],[w6,w5,w199,w3,w0,w2],[w9,w6,w5,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_5 : LevelN true s10_T 5 s10_d_5_5 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 217 [14337155786549425871,13381777356864746015,14940019935248174851,17994612114288877050,17992744586723118980,13617114036701970717,17357713882729664411,5606776611029686377,13186204695961807684,4558506898039307375,16115094555729190761,2160903048300133137,14934287920253582305,16087616972749665354,12848724630024716321,3611313244412549553,10517068271935692273,13636618965600248287,6140551791981925617,2440779568578158363,4734782028500980488,9820772590189403947,9532581859871077044,1004354744562348811,12989219495756035073,9941311013158228407,9088791041153173199,8626129894512730591,13645655200271184351,3593632773407991221,248843017714]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_6 : List (List Nat) := [[w6,w5,w7,w4,w0,w2],[w6,w5,w7,w4,w0],[w6,w5,w3,w72,w0,w2],[w8,w6,w5,w3,w0,w2],[w6,w5,w3,w51,w0,w2],[w41,w6,w5,w3,w0,w2],[w6,w5,w3,w4,w0,w20],[w14,w6,w5,w3,w4,w0],[w102,w9,w6,w1,w0,w2],[w9,w6,w1,w325,w0,w2],[w18,w6,w1,w4,w0,w2],[w6,w1,w4,w0,w16,w2],[w9,w8,w6,w1,w0,w2],[w9,w6,w1,w51,w0,w2],[w41,w9,w6,w1,w0,w2],[w1,w7,w123,w4,w0,w2],[w294,w1,w7,w4,w0,w2],[w6,w1,w122,w7,w0,w2],[w147,w6,w1,w7,w0,w2],[w6,w1,w4,w0,w11,w2],[w6,w1,w7,w72,w0,w2],[w8,w6,w1,w7,w0,w2],[w6,w1,w7,w51,w0,w2],[w41,w6,w1,w7,w0,w2],[w6,w1,w3,w124,w0,w2],[w6,w3,w124,w0,w2],[w165,w6,w1,w0,w2],[w6,w1,w3,w0,w2,w295],[w177,w6,w1,w3,w0,w2],[w6,w1,w17,w3,w0,w2],[w6,w17,w3,w0,w2],[w6,w1,w3,w0,w2,w155],[w6,w1,w3,w0,w99,w2],[w6,w1,w3,w148,w0,w2],[w6,w3,w148,w0,w2],[w6,w1,w3,w0,w225,w2],[w6,w1,w93,w3,w0,w2],[w6,w93,w3,w0,w2],[w6,w121,w3,w0,w2],[w6,w1,w77,w0,w2],[w6,w1,w3,w0,w83,w2],[w1,w3,w4,w0,w160,w2],[w65,w6,w1,w4,w0,w2],[w1,w333,w3,w4,w0,w2],[w6,w74,w3,w4,w0,w2],[w6,w57,w3,w4,w0,w2],[w6,w1,w27,w4,w0,w2],[w161,w1,w3,w4,w0,w2],[w6,w52,w3,w4,w0,w2],[w6,w101,w3,w4,w0,w2],[w6,w1,w131,w4,w0,w2],[w334,w1,w3,w4,w0,w2],[w6,w1,w3,w0,w420,w2],[w6,w1,w3,w0,w2,w421],[w6,w1,w328,w3,w0,w2],[w125,w1,w3,w0,w10,w2],[w125,w1,w3,w0,w2,w44],[w125,w6,w12,w3,w0,w2],[w125,w6,w5,w3,w0,w2],[w9,w125,w6,w1,w0,w2],[w125,w6,w1,w7,w0,w2],[w149,w1,w3,w0,w10,w2],[w149,w1,w3,w0,w2,w44],[w297,w6,w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_6 : LevelN true s10_T 5 s10_d_5_6 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 305 [13056462377784832128,13645684727470851509,16094557912062459125,2158454967405834801,16094654634554154915,17707994362039090225,15006521285812543284,16098235829499393680,3593613146574271537,11460334985636939765,5452999029186678538,6848604070864871195,17947891933791788528,1726390834166579033,18144943467059805087,4746763191963312925,16110534744830506170,17632823011451534145,16124045526308981540,2161237300655357249,14718291184606896051,16123764062565037244,16858151270466882881,5072290345195360735,5899482295633687220,4269415460186945268,11468872976043204420,16072678528099098111,7207819750556450881,2157990861886231702,2157860522518821253,16098484994150883221,6193208950669052753,4949770409578226362,2606434037088877348,3827493020172963791,16069720832705687559,18307659154450460993,7069263004025090241,1974381356553018214,14203788852871426643,2157259445862814448,1721787781869797,16072874139742897231,2158275706260533601,2746632074874384390,952035380912607]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_7 : List (List Nat) := [[w6,w296,w1,w3,w0,w2],[w422,w6,w1,w3,w0,w2],[w6,w149,w12,w3,w0,w2],[w6,w5,w149,w3,w0,w2],[w9,w6,w149,w1,w0,w2],[w6,w149,w1,w7,w0,w2],[w6,w329,w1,w0,w2],[w6,w1,w3,w0,w2,w423],[w6,w1,w424,w3,w0,w2],[w171,w6,w12,w3,w0,w2],[w171,w6,w5,w3,w0,w2],[w171,w6,w1,w7,w0,w2],[w19,w1,w3,w0,w10,w2],[w19,w1,w3,w10,w2],[w103,w1,w3,w0,w10,w2],[w1,w3,w0,w10,w2,w44],[w130,w1,w3,w0,w10,w2],[w1,w46,w3,w0,w10,w2],[w6,w1,w3,w10,w15,w2],[w6,w31,w1,w3,w10,w2],[w6,w12,w3,w0,w10,w2],[w6,w5,w3,w0,w10,w2],[w6,w1,w73,w3,w10,w2],[w6,w1,w0,w10,w25,w2],[w9,w6,w1,w3,w10,w2],[w9,w6,w1,w0,w10,w2],[w9,w6,w1,w10,w2],[w6,w1,w331,w3,w0,w2],[w6,w1,w7,w0,w10,w2],[w23,w6,w1,w0,w10,w2],[w6,w1,w3,w32,w10,w2],[w14,w6,w1,w3,w10,w2],[w6,w1,w3,w0,w126,w2],[w6,w1,w3,w0,w2,w185],[w141,w6,w1,w3,w0,w2],[w173,w6,w1,w3,w0,w2],[w1,w3,w0,w10,w15,w2],[w1,w3,w10,w15,w2],[w21,w1,w3,w0,w10,w2],[w31,w1,w3,w10,w2],[w30,w1,w3,w0,w10,w2],[w12,w1,w3,w0,w10,w2],[w12,w3,w0,w10,w2],[w1,w3,w0,w10,w2,w13],[w24,w1,w3,w0,w10,w2],[w5,w1,w3,w0,w10,w2],[w5,w3,w0,w10,w2],[w1,w73,w3,w10,w2],[w1,w0,w10,w25,w2],[w9,w1,w3,w0,w10,w2],[w9,w1,w3,w10,w2],[w9,w1,w0,w10,w2],[w9,w1,w10,w2],[w1,w331,w3,w0,w10,w2],[w297,w1,w3,w0,w10,w2],[w1,w7,w3,w0,w10,w2],[w1,w7,w0,w10,w2],[w35,w1,w3,w0,w10,w2],[w23,w1,w0,w10,w2],[w1,w3,w32,w10,w2],[w1,w3,w0,w10,w2,w20],[w14,w1,w3,w0,w10,w2],[w14,w1,w3,w10,w2],[w1,w3,w0,w126,w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_7 : LevelN true s10_T 5 s10_d_5_7 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 506 [17964619267084411359,2159020681959859741,2157985269148415094,12934056947883291766,13122920187497422322,16138352449724348914,17862997909045771617,8068745049621370397,2160428059446867391,16133052736545611734,2818673313670754673,16952310808458228409,7430364829657275892,2276321076898346111,13383415923056967345,17994996386567233011,17806656500972640029,15254116207794450719,9175835697483826764,7430375020047622390,17834781225319494111,16116164224008292381,16070115548373928833,17559594449489211489,12670910521954745130,2157384608490462707,2158771488773872409,9358312886477381543,656954357346466231,4806627090233163295,9358269545959494111,7108964989098062777,10511122783600546271,9358261351551721287,7607106943466058683,10511185182732448692,16092484696491499003,729008009037872785,2250524374666966191,17560838827699921846,8799460422047193629,13448275815325802975,18132019776968580931,16120949273788140061,8862699097656375201,3416809013577298399,5412750272448110074,17848292449403122143,11177359719629884189,18208580763190473183,12817221578562592674,17420450278345144767,4268319475312335633,17631376264284846735,16098952190351100189,2159407711683212737,2157540240804405132,18285142029870084012,15122976496993430557,2157457119856369137,15122908456976244583,11321478618560667126,12817028747957555679,12878939903163637234,17995770445191574450,17560062281507683189,17562683515620502410,13381243151358881053,11189672340207050233,13383113894360375775,16126297302500357625,13033944654389294049,17789745256919342585,4285167975377108509,12626928001497554688,18005918232084345778,16126860283323854365,2158261730052799969,17428665704468570094,4273667504970106865,18348192347343781787,16090268544136080157,2158897540435408321,17625838925521215343,4322362674821938717,13033944937370083807,2157234812361448953,17991717912451342203,16118134550724287773,13380460434845203441,16077284360545893577,17294631805869027807,16085485875875483693,17510804159561855697,17950775403066638381,15122959034430955999,17726976618744951475,5556872057594802221,10389227887061318459,206949323437306335,12695073206374101946,13619694024603206367,7862715088327639545,206949658176442847,16077320700861303550,16087160092950917361,13970072714257612401,10168556014442126832,17443249910940824031,16095616560103633197,2280078425841]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_8 : List (List Nat) := [[w1,w3,w0,w10,w2,w185],[w141,w1,w3,w0,w10,w2],[w173,w1,w3,w0,w10,w2],[w6,w1,w3,w0,w2,w218],[w6,w1,w3,w0,w172,w2],[w19,w1,w3,w0,w2,w44],[w19,w1,w46,w3,w0,w2],[w19,w6,w12,w3,w0,w2],[w19,w6,w5,w3,w0,w2],[w19,w9,w6,w1,w0,w2],[w19,w6,w1,w7,w0,w2],[w19,w1,w17,w3,w0,w2],[w19,w17,w3,w0,w2],[w19,w1,w3,w0,w2,w218],[w19,w1,w3,w0,w172,w2],[w19,w21,w1,w3,w0,w2],[w19,w12,w1,w3,w0,w2],[w19,w12,w3,w0,w2],[w19,w1,w3,w0,w2,w13],[w24,w19,w1,w3,w0,w2],[w19,w5,w1,w3,w0,w2],[w19,w5,w3,w0,w2],[w19,w1,w0,w25,w2],[w19,w9,w1,w3,w0,w2],[w19,w9,w1,w0,w2],[w19,w1,w7,w3,w0,w2],[w19,w1,w7,w0,w2],[w35,w19,w1,w3,w0,w2],[w19,w23,w1,w0,w2],[w19,w1,w3,w0,w2,w20],[w19,w14,w1,w3,w0,w2],[w6,w1,w68,w3,w15,w2],[w6,w12,w68,w3,w0,w2],[w6,w5,w68,w3,w0,w2],[w253,w6,w1,w3,w0,w2],[w253,w6,w1,w0,w2],[w6,w1,w3,w0,w2,w429],[w6,w430,w1,w3,w0,w2],[w9,w6,w1,w68,w3,w2],[w9,w6,w1,w68,w2],[w6,w1,w68,w7,w0,w2],[w23,w6,w1,w68,w0,w2],[w14,w6,w1,w68,w3,w2],[w6,w1,w3,w0,w293,w2],[w103,w1,w3,w0,w2,w44],[w103,w6,w12,w3,w0,w2],[w9,w103,w6,w1,w0,w2],[w103,w6,w1,w7,w0,w2],[w1,w46,w3,w0,w2,w44],[w6,w12,w3,w0,w2,w44],[w6,w1,w3,w0,w44,w13],[w6,w5,w1,w3,w0,w44],[w6,w5,w3,w0,w2,w44],[w6,w5,w3,w0,w44],[w6,w254,w3,w0,w2,w44],[w6,w1,w0,w25,w2,w44],[w9,w6,w1,w0,w2,w44],[w6,w1,w7,w0,w2,w44],[w23,w6,w1,w0,w2,w44],[w6,w1,w70,w3,w0,w2],[w6,w1,w70,w0,w2,w44],[w6,w1,w70,w0,w2],[w431,w6,w1,w0,w2,w44],[w237,w6,w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_8 : LevelN true s10_T 5 s10_d_5_8 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 366 [17428908224865227231,3313648631034228214,16653737558007298897,17428788849717403451,12474392082983759359,5899476998887633375,2614091027508490937,11614204405113499129,3311485734755490636,5899529823190179777,16130646116962328473,3313544177528993393,17617912360297888225,2512970105187459373,3140154828849234608,3112600840667538143,2512810964218356447,14155340481225945781,9380427801257238420,18096272140377072351,2512746862971175469,3314124720490541273,3665663817032065010,13025310481368428017,17560998259609251314,17965472398973047341,2512799882334398237,10533348000870378999,3665828039552589644,16370018615505923579,10572304596808446687,3313843242711882539,3311186151329184659,17560290969467431732,6065772841187093426,18100775744299737823,3599258869097522221,1382041185915368575,18244891069814026975,16110552311308186669,4818617592747783234,13898880525731146491,3110785519172825779,4818837504938663884,2607020422006582768,12989190024505348831,8151257137710859762,17706516790411154143,16097322974786307373,17296446963858667346,12948325821774275885,6137830503944105459,743902357748578226,5971539094763098847,12894852810115722749,3312150639096845023,5971673247892299653,16112496478404357629,16135070710270917970,17681033710200025698,3310813840479561261,17822483112399387462,16102108036832878481,3312787713076098146,16111379133189250982,14280338698947197458,18402517207096320735,16079871509587232557,3313103271587870305,16070377148134701895,8587784390408437346,18046451022254600927,11599411025338693165,17328271228983440048,16093100833492633389,3313367153907533170,7124525483099873201,13199472658086243831,8318957292481966815,3313648628571234112,71]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_9 : List (List Nat) := [[w6,w1,w252,w0,w2],[w6,w1,w3,w0,w96,w2],[w6,w1,w3,w96,w2],[w6,w1,w3,w241,w2],[w130,w1,w46,w3,w0,w2],[w130,w6,w12,w3,w0,w2],[w130,w6,w5,w3,w0,w2],[w130,w9,w6,w1,w0,w2],[w130,w6,w1,w7,w0,w2],[w6,w12,w46,w3,w0,w2],[w6,w1,w46,w3,w0,w13],[w6,w5,w1,w46,w3,w0],[w6,w5,w46,w3,w0,w2],[w6,w5,w46,w3,w0],[w432,w6,w1,w3,w0,w2],[w6,w1,w3,w0,w181,w2],[w6,w1,w46,w0,w25,w2],[w9,w6,w1,w46,w0,w2],[w6,w1,w46,w7,w0,w2],[w23,w6,w1,w46,w0,w2],[w6,w1,w3,w235,w0,w2],[w151,w6,w1,w0,w2],[w6,w1,w3,w0,w2,w100],[w6,w1,w3,w0,w100],[w6,w53,w1,w3,w0,w2],[w6,w53,w1,w3,w0],[w6,w5,w60,w3,w0,w2],[w6,w60,w1,w7,w0,w2],[w6,w12,w3,w0,w15,w2],[w6,w5,w3,w0,w15,w2],[w6,w1,w0,w15,w25,w2],[w9,w6,w1,w0,w15,w2],[w6,w1,w216,w3,w0,w2],[w6,w1,w7,w0,w15,w2],[w23,w6,w1,w0,w15,w2],[w6,w1,w3,w0,w49,w2],[w6,w1,w3,w0,w2,w152],[w79,w6,w1,w3,w0,w2],[w56,w6,w1,w3,w0,w2],[w6,w323,w1,w3,w0,w2],[w6,w1,w3,w0,w2,w75],[w6,w1,w3,w0,w58,w2],[w21,w6,w5,w3,w0,w2],[w21,w9,w6,w1,w0,w2],[w21,w6,w1,w7,w0,w2],[w6,w64,w1,w3,w0,w2],[w6,w64,w1,w0,w2],[w6,w1,w3,w0,w2,w298],[w6,w1,w112,w3,w0,w2],[w6,w31,w12,w3,w0,w2],[w6,w31,w5,w3,w0,w2],[w6,w31,w1,w7,w0,w2],[w23,w6,w31,w1,w0,w2],[w6,w1,w3,w84,w0,w2],[w6,w1,w3,w0,w54,w2],[w6,w12,w3,w0,w2,w13],[w6,w5,w12,w3,w0,w2],[w6,w5,w12,w3,w0],[w9,w6,w12,w1,w0,w2],[w6,w12,w1,w7,w0,w2],[w6,w12,w3,w84,w0,w2],[w6,w3,w84,w0,w2],[w12,w3,w84,w0,w2],[w6,w12,w3,w0,w54,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_9 : LevelN true s10_T 5 s10_d_5_9 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 365 [16124907520427684276,8205278039000661362,8277351626175146830,3311357877006584398,16080991072247013128,17598822882495820674,3311186647996913709,16071145793630710648,16124907531954681986,15505319255618744706,3312713533215638239,8277519555543359368,17806656505284339710,3311415523118284447,6930761609975619448,17467355050223205298,16129692627978139693,584892232122890370,16730292825827840735,17335163897572721375,1737824869277505837,17326072207086844196,4120217182407690541,17339124178485841869,16068962779801303085,10583216904038216850,17832334741423599093,10583216904045889837,10583313411429317494,2989144267004178948,8976482925016136507,17705251982898510706,16116463278571346221,3314247864062705042,10583381256422219593,12744221433802595837,12715333705283481075,15644928977239875058,3314529340666843615,17483782079443492634,11736139426279930413,12703016221443501552,4192276908026772299,16103502304491037871,11736142793136797602,6489114765538025257,18060243308998271711,2158266016815848282,3313421029526420298,11736356637200539594,7646531673151188783,5529025761683123698,8924496152517013615,11736199428428652301,3111408668147068414,3311186824480554176,12889103319275069370,12889129141344055301,17458989135392615926,8841374876065827629,7706339757558279674,2932651988757324511,940686841890942455,16074185770595688927,2485620717000719282,4968009240653291999,14041988507651519199,16116027649913498144,543578709420602050]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_10 : List (List Nat) := [[w6,w217,w12,w3,w0,w2],[w6,w12,w73,w3,w0,w2],[w6,w12,w0,w25,w2],[w9,w6,w12,w3,w0,w2],[w9,w6,w12,w0,w2],[w6,w12,w7,w3,w0,w2],[w6,w12,w7,w0,w2],[w35,w6,w12,w3,w0,w2],[w23,w6,w12,w0,w2],[w6,w12,w3,w32,w0,w2],[w6,w12,w3,w0,w2,w20],[w61,w6,w12,w3,w0,w2],[w14,w6,w12,w3,w0,w2],[w6,w5,w3,w0,w2,w13],[w6,w1,w0,w25,w2,w13],[w9,w6,w1,w0,w2,w13],[w6,w1,w7,w3,w0,w13],[w6,w1,w7,w0,w2,w13],[w6,w1,w7,w0,w13],[w35,w6,w1,w3,w0,w13],[w23,w6,w1,w0,w2,w13],[w6,w1,w39,w3,w0,w2],[w6,w1,w39,w0,w2,w13],[w6,w1,w39,w0,w2],[w205,w6,w1,w0,w2,w13],[w6,w1,w3,w0,w13,w20],[w14,w6,w1,w3,w0,w13],[w55,w6,w1,w3,w0,w2],[w6,w236,w1,w3,w0,w2],[w6,w1,w43,w0,w2],[w6,w1,w3,w0,w59,w2],[w24,w6,w5,w3,w0,w2],[w24,w9,w6,w1,w0,w2],[w24,w6,w1,w7,w0,w2],[w6,w201,w1,w3,w0,w2],[w6,w1,w3,w0,w33,w2],[w6,w5,w1,w0,w25,w2],[w9,w6,w5,w1,w0,w2],[w6,w5,w1,w7,w3,w0],[w6,w5,w1,w7,w0,w2],[w6,w5,w1,w7,w0],[w35,w6,w5,w1,w3,w0],[w23,w6,w5,w1,w0,w2],[w6,w5,w1,w3,w0,w20],[w14,w6,w5,w1,w3,w0],[w6,w5,w254,w3,w0,w2],[w104,w6,w5,w3,w0,w2],[w6,w5,w201,w3,w0,w2],[w6,w157,w5,w3,w0,w2],[w6,w5,w3,w0,w33,w2],[w56,w6,w5,w3,w0,w2],[w6,w5,w88,w3,w0,w2],[w6,w5,w73,w3,w0,w2],[w6,w5,w0,w25,w2],[w9,w6,w5,w3,w0,w2],[w9,w6,w5,w0,w2],[w6,w5,w7,w3,w0,w2],[w6,w5,w7,w3,w0],[w6,w5,w7,w0,w2],[w6,w5,w7,w0],[w35,w6,w5,w3,w0,w2],[w35,w6,w5,w3,w0],[w23,w6,w5,w0,w2],[w6,w5,w3,w32,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_10 : LevelN true s10_T 5 s10_d_5_10 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 438 [12816976456039117279,3311485890999803760,16101582051721994076,10445451619489149873,14042078700030930423,16112804107706375672,3313737692028467906,17761946439261544412,16132507352763947805,12282928341877388114,18136804880620696031,8773821229547925282,9206166292030092727,229112598908018935,3310659056534681015,3312286603901329197,17713466171024662349,17929638795250461997,17425235843143408941,16099031297140694061,15194964117613837266,16348063546135621117,6603400419049614832,12817150471923641840,3439956204281081342,12751801413587054076,3311750887997765040,18424752858060230605,16126596395449656109,13820156374428808418,18243504151859470837,16069092920882414047,3310921840157942209,9092195275320205891,16347790296068775680,3312084024920059383,18234932152177450894,17469265171240378256,13322456598814318496,17851756495437508085,16094772144585559597,7273877220806081506,15195069473989024603,17780738387306491387,16069038066079064877,3310412769973370594,11736373129873907487,16009719375312137722,2467741640126567154,3311970348986917599,17500835263459958744,8011331672997845793,12889160493930430943,11470095623853649393,16080700325450412767,3313790468048679074,16094601926912696287,17445482303455218,17511085105717773279,279121999310045245,10011509684858535413,12723478076981850847,17871373331022181813,12699581418793832509,16127458418219768667,13764091040379550913,4463370554220344757,16068915204784906017,3314299543006082945,10583448326627319715,14640621863078669809,17705360834915334415,16071930984460415293,13970014440175022433,6566017300673277439,16094582204271877979,17705624719568271635,14064171741368541245,3312822897716621919,18019992416550051768,4466185305499308349,17464925536321265601,17383320313833410349,17448034650804986847,16077039197950510877,3312488647205191186,16135885048210775839,4466711972975343858,2584875137176428304,9384923365677088246,16110006948457292535,18171843563392300641,16081542816938828349,16094558780728393266,17297252096020953891,16115618890685299997,18240668941136919682,6578947577132081725,3166255225709535]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_11 : List (List Nat) := [[w6,w5,w3,w0,w2,w20],[w6,w5,w3,w0,w20],[w61,w6,w5,w3,w0,w2],[w14,w6,w5,w3,w0,w2],[w14,w6,w5,w3,w0],[w6,w1,w3,w211,w0,w2],[w1,w3,w211,w0,w2],[w212,w1,w3,w0,w2],[w6,w1,w3,w178,w0,w2],[w6,w1,w3,w0,w2,w299],[w127,w6,w1,w3,w0,w2],[w6,w1,w73,w7,w0,w2],[w6,w1,w0,w25,w2,w20],[w14,w6,w1,w0,w25,w2],[w6,w1,w0,w29,w2],[w6,w330,w1,w3,w0,w2],[w6,w1,w91,w3,w0,w2],[w18,w6,w1,w3,w0,w2],[w6,w1,w3,w0,w2,w113],[w94,w6,w1,w3,w0,w2],[w6,w1,w3,w0,w16,w2],[w9,w6,w1,w7,w0,w2],[w35,w9,w6,w1,w0,w2],[w425,w9,w6,w1,w0,w2],[w9,w6,w330,w1,w0,w2],[w297,w9,w6,w1,w0,w2],[w9,w426,w6,w1,w0,w2],[w134,w9,w6,w1,w0,w2],[w9,w6,w1,w91,w0,w2],[w109,w9,w6,w1,w0,w2],[w9,w6,w150,w1,w0,w2],[w18,w9,w6,w1,w0,w2],[w18,w6,w1,w0,w2],[w9,w6,w1,w0,w2,w113],[w94,w9,w6,w1,w0,w2],[w9,w6,w1,w0,w16,w2],[w6,w1,w0,w16,w2],[w9,w6,w1,w0,w2,w20],[w9,w14,w6,w1,w0,w2],[w6,w1,w3,w123,w0,w2],[w6,w1,w3,w47,w0,w2],[w35,w6,w1,w7,w0,w2],[w6,w1,w3,w0,w11,w2],[w280,w6,w1,w7,w0,w2],[w6,w1,w7,w123,w0,w2],[w294,w6,w1,w7,w0,w2],[w6,w296,w1,w7,w0,w2],[w6,w132,w1,w7,w0,w2],[w6,w1,w7,w47,w0,w2],[w45,w6,w1,w7,w0,w2],[w104,w6,w1,w7,w0,w2],[w6,w1,w174,w7,w0,w2],[w6,w1,w7,w0,w11,w2],[w6,w1,w0,w11,w2],[w18,w6,w1,w7,w0,w2],[w69,w6,w1,w7,w0,w2],[w6,w1,w7,w32,w0,w2],[w6,w1,w7,w0,w2,w20],[w61,w6,w1,w7,w0,w2],[w14,w6,w1,w7,w0,w2],[w6,w435,w1,w3,w0,w2],[w35,w6,w95,w3,w0,w2],[w6,w1,w95,w3,w0,w2],[w6,w95,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_11 : LevelN true s10_T 5 s10_d_5_11 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 383 [18168611342804177631,6709784224944816957,17452538894140588767,16104940386528473917,4464813114851718419,18104333329313816435,16136166538232140605,4465916766470911442,16104060783621824465,4463405742098873875,4463816195635797939,3737742765845635011,16114426146810183165,9653696558807251329,17439028194311754463,5489314439115018301,11237393612221383647,6642233644307662059,3099670560422233055,4463718407825645382,16126578757800312596,4467346388853585411,15870527023430622980,9240808379459583473,15038069203111525879,4890786316290219777,12876709289374117893,7795158400930954738,18015489011039982303,16088051877846954045,13208791753906193731,8948085128213437939,17479664155731705330,4890678426681466819,15799717124823506762,4464441481548919729,15293645801319030752,17717688649157329887,6043765957504004157,15572880721240735216,2158262277440189360,2157879390065561592,4465246591390048174,16076669922877628213,4464848299257363937,1432142611184082884,3419707640832671216,17789745233340248509,16128848167614484253,4466975857074633154,17433961729625415441,2136181739320486957,9799625942547430575,17578076515247264735,3223502003642553661,17428787750019129132,17671560144759303668,17551336400781075423,16130818528958733101,17393991378022562530,1602702949541160509,4464496456490676253,17466048978824191798,16079572462305517085,4464584419274192915,16079613047017961062,14122237159020558179,9673168301772250608,12692233942518928351,1314481973121924593,2584832841577358303,16590695207700139506,12754162121138106399,3312132740940362160,17428657045806243615,3310783301618384377,2584827858131345268,17469990219981078005,16106048740940295965,4464389801917675842,16348044854497107767,7079089152552021490,8349488157839056669,4466429398571937798,8349523342211145586,16105503362503389688,4466710873330547059,18164107287909748913,16129428744935814973,4463212228673142387,17302215407419252504,2767248657506885405,17754796546528453599,16094593119074320429,392288927043]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_12 : List (List Nat) := [[w35,w6,w114,w3,w0,w2],[w6,w114,w3,w0,w2],[w6,w1,w3,w0,w81,w2],[w6,w1,w0,w37,w2],[w23,w6,w1,w32,w0,w2],[w23,w6,w1,w0,w2,w20],[w61,w23,w6,w1,w0,w2],[w14,w23,w6,w1,w0,w2],[w6,w1,w3,w0,w160,w2],[w1,w3,w0,w160,w2],[w169,w1,w3,w0,w2],[w6,w1,w3,w0,w117,w2],[w65,w6,w1,w3,w0,w2],[w65,w6,w1,w0,w2],[w6,w1,w3,w32,w2,w20],[w6,w1,w333,w3,w0,w2],[w6,w74,w3,w0,w2,w20],[w6,w74,w3,w0,w2],[w6,w57,w1,w3,w0,w2],[w6,w57,w3,w0,w2,w20],[w6,w57,w3,w0,w2],[w6,w1,w27,w3,w0,w2],[w6,w1,w27,w0,w2,w20],[w6,w1,w27,w0,w2],[w162,w6,w1,w0,w2,w20],[w14,w6,w1,w3,w2,w20],[w6,w161,w1,w3,w0,w2],[w161,w1,w3,w0,w2],[w137,w1,w3,w0,w2],[w6,w1,w52,w3,w0,w2],[w6,w52,w3,w0,w2],[w6,w101,w3,w0,w2],[w6,w1,w131,w3,w0,w2],[w6,w1,w131,w0,w2],[w61,w14,w6,w1,w3,w2],[w6,w334,w1,w3,w0,w2],[w6,w1,w48,w3,w0,w2],[w18,w14,w6,w1,w0,w2],[w106,w14,w6,w1,w0,w2],[w6,w1,w158,w3,w0,w2],[w1,w3,w4,w0,w58,w2],[w21,w5,w3,w4,w0,w2],[w21,w1,w7,w4,w0,w2],[w136,w1,w4,w0,w2],[w1,w628,w4,w0,w2],[w151,w1,w4,w0,w2,w13],[w151,w5,w1,w4,w0,w2],[w151,w1,w51,w4,w0,w2],[w41,w151,w1,w4,w0,w2],[w133,w1,w7,w4,w0,w2],[w133,w1,w3,w0,w2,w13],[w133,w5,w1,w3,w0,w2],[w133,w1,w7,w3,w0,w2],[w133,w1,w7,w0,w2],[w35,w133,w1,w3,w0,w2],[w23,w133,w1,w0,w2],[w5,w1,w3,w4,w0,w100],[w1,w7,w3,w4,w0,w100],[w1,w7,w4,w0,w100],[w23,w1,w4,w0,w100],[w1,w188,w4,w0,w2],[w1,w188,w3,w4,w0,w100],[w1,w188,w4,w0,w100],[w629,w1,w4,w0,w100]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_12 : LevelN true s10_T 5 s10_d_5_12 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 355 [206921172215127899,18321733414256028401,18024495462969992765,16089424060417635389,1598210172900995842,14042073315325215711,4464619599420341759,6358503037708611432,15194951826047206367,9502450232284691952,4463834156724862456,7511425629668898728,15194976720940040927,17974955983266528754,16088242468795676733,8349457291903103954,577269195879609018,13083483700011921872,17641408135859023347,2539456431663346237,16080802325306997279,16102534855613348610,4463808265980867427,16122937202425716696,5061469029066587970,17668711539353088991,12743003300398326589,3310236847341171121,3737775682372165485,14118786872443616752,3737827728409768927,15194950201537799825,18335243953450991095,5672652633454385213,16085498800352318175,12949603295165595507,4463212225518861091,8625021361648778152,4268034876546211643,4463595697425011423,10655499186293956536,16131944403503931136,17466049414386680211,7511425681589268525,18245171711567021023,2971797265789686061,2971804982712791583,17623393600844838223,2194574311864355133,17813025012329427797,7583485033862617405,16174840649759560671,8409549349455478257,16077292905675846839,9769116444053599890,8122088797468576619,9841173443000366983,5412010865383281631,13022602385813594023,13220447597275883636,176]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_13 : List (List Nat) := [[w136,w53,w1,w4,w0,w2],[w476,w53,w1,w4,w0,w2],[w53,w1,w3,w4,w0,w13],[w5,w53,w1,w3,w4,w0],[w53,w1,w7,w3,w4,w0],[w53,w1,w7,w4,w0,w2],[w53,w1,w7,w4,w0],[w35,w53,w1,w3,w4,w0],[w23,w53,w1,w4,w0,w2],[w23,w53,w1,w4,w0],[w53,w1,w3,w51,w4,w0],[w41,w53,w1,w3,w4,w0],[w136,w53,w1,w3,w4,w0],[w136,w53,w1,w4,w0],[w476,w53,w1,w4,w0],[w53,w630,w1,w3,w4,w0],[w631,w53,w1,w3,w4,w0],[w53,w632,w1,w3,w4,w0],[w203,w1,w3,w4,w15,w2],[w203,w1,w3,w4,w2],[w60,w1,w7,w4,w15,w2],[w60,w1,w3,w15,w107,w2],[w19,w60,w1,w3,w15,w2],[w140,w1,w3,w4,w0,w2],[w60,w1,w7,w4,w0,w13],[w60,w1,w39,w4,w0,w2],[w1,w3,w4,w0,w437,w2],[w5,w60,w1,w7,w4,w0],[w1,w3,w159,w4,w0,w2],[w1,w7,w159,w4,w0,w2],[w1,w159,w4,w0,w2],[w633,w1,w3,w4,w0,w2],[w1,w634,w4,w0,w2],[w60,w1,w4,w37,w2],[w60,w3,w4,w148,w0,w2],[w635,w1,w3,w4,w0,w2],[w60,w1,w77,w4,w0,w2],[w60,w1,w3,w4,w83,w2],[w1,w3,w28,w0,w15,w2],[w21,w9,w1,w4,w15,w2],[w21,w1,w3,w15,w26,w2],[w21,w8,w1,w3,w15,w2],[w21,w5,w3,w4,w15,w2],[w21,w1,w7,w4,w15,w2],[w21,w1,w3,w15,w107,w2],[w19,w21,w1,w3,w15,w2],[w40,w1,w3,w0,w15,w2],[w214,w1,w3,w4,w0,w2],[w5,w12,w3,w4,w0,w15],[w12,w3,w204,w0,w15,w2],[w40,w12,w3,w0,w15,w2],[w214,w12,w3,w4,w0,w2],[w214,w3,w4,w0,w15,w2],[w5,w3,w4,w0,w15,w2],[w12,w4,w0,w15,w25,w2],[w9,w12,w4,w0,w15,w2],[w12,w7,w4,w0,w15,w2],[w23,w12,w4,w0,w15,w2],[w12,w3,w0,w15,w26,w2],[w8,w12,w3,w0,w15,w2],[w12,w3,w163,w4,w0,w2],[w12,w3,w0,w15,w107,w2],[w19,w12,w3,w0,w15,w2],[w1,w7,w4,w0,w15,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_13 : LevelN true s10_T 5 s10_d_5_13 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 242 [17623675282885833589,17695733082723674637,8451967354653747501,17533890743534337013,805709697495312701,6967269881926161375,13220291683518616543,1005872679002961076,16666540073244876682,824354340880642226,17959782664149879563,17484063482183721951,11808284995160783421,7655539528216231413,1527181929372442427,4465780686006908815,14697677563862317641,13348098070209999787,16092762950231303135,17911905726414846883,13406641626312595757,11808239598947963615,5428890699896077817,808245865602954571,18056021035143325451,16087052169185315133,4465389617006468499,7059000252742730985,4466906585435513823,11808264461108508138,17610011760083729852,5546814031301429773,12961353396533845836,18240386704151404305,16081015056172530493,12502048503002690739,12961108205509069132,2159392317995879926,3313113574065561529,19]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_14 : List (List Nat) := [[w1,w39,w4,w0,w15,w2],[w55,w1,w3,w4,w15,w2],[w1,w3,w4,w0,w49,w13],[w56,w1,w3,w4,w0,w2],[w12,w3,w4,w0,w15,w2],[w1,w43,w4,w0,w15,w2],[w1,w3,w42,w0,w15,w2],[w1,w3,w4,w0,w636,w2],[w24,w5,w3,w4,w0,w15],[w1,w3,w4,w33,w15,w2],[w5,w1,w7,w4,w0,w15],[w5,w1,w3,w4,w0,w49],[w79,w5,w1,w3,w4,w0],[w5,w3,w4,w33,w15,w2],[w5,w88,w3,w4,w15,w2],[w5,w52,w3,w4,w0,w2],[w5,w4,w0,w15,w25,w2],[w9,w5,w4,w0,w15,w2],[w5,w7,w3,w4,w0,w15],[w5,w7,w4,w0,w15,w2],[w5,w7,w4,w0,w15],[w35,w5,w3,w4,w0,w15],[w23,w5,w4,w0,w15,w2],[w5,w3,w0,w15,w26,w2],[w8,w5,w3,w0,w15,w2],[w5,w3,w163,w4,w0,w2],[w5,w3,w0,w15,w107,w2],[w19,w5,w3,w0,w15,w2],[w5,w3,w4,w0,w15,w20],[w14,w5,w3,w4,w0,w15],[w5,w3,w4,w0,w49,w15],[w79,w5,w3,w4,w0,w15],[w19,w1,w0,w15,w25,w2],[w1,w4,w15,w25,w2,w20],[w1,w4,w0,w49,w25,w2],[w1,w4,w0,w25,w2,w152],[w79,w1,w4,w0,w25,w2],[w56,w1,w4,w0,w25,w2],[w1,w4,w0,w15,w29,w2],[w18,w1,w4,w0,w15,w2],[w1,w4,w0,w16,w15,w2],[w9,w1,w163,w4,w0,w2],[w9,w1,w0,w15,w107,w2],[w19,w9,w1,w0,w15,w2],[w9,w1,w4,w0,w49,w2],[w9,w1,w4,w0,w2,w152],[w79,w9,w1,w4,w0,w2],[w56,w9,w1,w4,w0,w2],[w477,w1,w3,w0,w15,w2],[w19,w1,w216,w3,w0,w2],[w477,w1,w3,w0,w2],[w637,w1,w3,w4,w0,w2],[w8,w1,w216,w3,w0,w2],[w1,w3,w4,w0,w15,w135],[w1,w3,w4,w0,w15,w86],[w109,w19,w1,w3,w0,w2],[w1,w3,w4,w15,w11,w2],[w1,w3,w4,w0,w176,w2],[w338,w1,w3,w4,w0,w2],[w1,w7,w4,w15,w11,w2],[w1,w4,w0,w15,w11,w2],[w1,w4,w15,w11,w2],[w69,w1,w7,w4,w15,w2],[w1,w7,w4,w0,w176,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_14 : LevelN true s10_T 5 s10_d_5_14 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 222 [4464410672103612187,16088623973175244699,10583448083355269555,3311758382719450623,4466361225997841763,3665889680889667531,3665682379607846392,2035047330708405753,3665697266405138193,4465533632668491659,4467205653134565323,14114118770574483276,11258428163647880689,18213647317603107807,3665908372691999805,16081015058336797949,17434329126381944370,16121828871594945597,975308337036975299,14114259508028805599,4818584686243864351,14114147027634085648,18103890466580545023,15504489251163226847,16092118026752441845,4464707563829458131,4463863136284176396,14114049501342981949,17493023149140079025,4286650550652458029,689578043601034043,3509773967236191199,15267058966947159809,12978039033650152554,13636321002199888690,18146093396206400979,3311038795666672957,14114228515555717732,17709243673893592884,9524542285440605501,15267004047743123135,10033444598229908991,17781301203619722207,16419883392039853629,16419900919729368563,8952578626082979317,602335232735]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_15 : List (List Nat) := [[w338,w1,w7,w4,w0,w2],[w1,w7,w0,w15,w26,w2],[w8,w1,w7,w0,w15,w2],[w1,w7,w163,w4,w0,w2],[w1,w7,w0,w15,w107,w2],[w19,w1,w7,w0,w15,w2],[w1,w7,w4,w0,w49,w2],[w56,w1,w7,w4,w0,w2],[w95,w3,w4,w0,w15,w2],[w114,w3,w4,w0,w15,w2],[w1,w7,w4,w0,w15,w2],[w1,w3,w4,w0,w638,w2],[w1,w3,w4,w0,w639,w2],[w1,w4,w0,w37,w15,w2],[w8,w23,w1,w0,w15,w2],[w19,w23,w1,w0,w15,w2],[w23,w1,w4,w0,w49,w15],[w23,w1,w4,w0,w49,w2],[w23,w1,w4,w0,w49],[w79,w23,w1,w4,w0,w15],[w79,w23,w1,w4,w0],[w56,w23,w1,w4,w0,w2],[w30,w1,w3,w0,w15,w2],[w30,w3,w0,w15,w2],[w1,w3,w0,w49,w26,w2],[w56,w1,w3,w0,w26,w2],[w1,w17,w3,w0,w15,w2],[w17,w3,w0,w15,w2],[w8,w1,w3,w0,w49,w2],[w8,w1,w3,w0,w2,w152],[w79,w8,w1,w3,w0,w2],[w56,w8,w1,w3,w0,w2],[w640,w1,w3,w4,w0,w2],[w1,w3,w0,w49,w107,w2],[w56,w1,w3,w0,w107,w2],[w19,w17,w3,w0,w15,w2],[w19,w1,w3,w10,w15,w2],[w19,w1,w3,w0,w49,w2],[w19,w1,w3,w0,w2,w152],[w79,w19,w1,w3,w0,w2],[w19,w56,w1,w3,w0,w2],[w1,w3,w51,w4,w0,w49],[w93,w3,w4,w0,w15,w2],[w121,w3,w4,w0,w15,w2],[w1,w77,w4,w0,w15,w2],[w1,w3,w4,w0,w641,w2],[w1,w3,w4,w0,w642,w2],[w41,w1,w3,w4,w0,w49],[w74,w3,w4,w0,w15,w2],[w57,w3,w4,w0,w15,w2],[w1,w27,w4,w0,w15,w2],[w1,w3,w4,w0,w49,w20],[w1,w3,w4,w0,w54,w2],[w48,w3,w4,w0,w15,w2],[w78,w3,w4,w0,w15,w2],[w1,w3,w4,w0,w59,w2],[w14,w1,w3,w4,w0,w49],[w79,w14,w1,w3,w4,w0],[w189,w1,w3,w0,w15,w2],[w1,w3,w4,w0,w49,w152],[w56,w1,w3,w4,w0,w49],[w1,w3,w0,w49,w643,w2],[w189,w1,w3,w0,w49,w2],[w189,w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_15 : LevelN true s10_T 5 s10_d_5_15 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 225 [14991913354249780720,996385873446101983,18141589791410741196,14708261588865903933,17502078713917400031,17359439197783444731,6727883011047550013,4818595294275845616,13847792541843303163,18150596645543261292,16419890105073782333,17950782844926049790,16076427849574071792,13708383139497279731,1941793468463668573,11948880900923515871,18022997793672655839,18072960684443815949,7358703662689565229,7186216545779839924,11353079818925357526,17572833806487117803,17722754569278012916,16809364389596057405,18004896503753054530,5296019817673775677,645104840518591455,16104658936247812425,1942164006370148323,17572851398576174047,5521591123597057868,17794811809228637151,13780437332477867053,9168764739770862651,4712228519729558495,6792236816476300292,12885888206804828895,17396653738521079281,62792410160558093,351104796987311773,13975957119760079600,196720083030897332]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_16 : List (List Nat) := [[w1,w255,w4,w0,w15,w2],[w57,w1,w3,w4,w0,w2],[w1,w255,w4,w0,w2],[w55,w1,w3,w4,w0,w2],[w1,w200,w4,w0,w15,w2],[w1,w3,w339,w0,w15,w2],[w1,w3,w4,w0,w49,w2],[w79,w56,w1,w3,w4,w0],[w1,w200,w4,w0,w2],[w1,w3,w339,w0,w2],[w56,w48,w3,w4,w0,w2],[w1,w48,w3,w4,w0,w2],[w56,w1,w3,w4,w33,w2],[w1,w3,w4,w0,w33,w2],[w8,w1,w478,w3,w0,w2],[w1,w3,w164,w0,w58,w2],[w21,w5,w3,w164,w0,w2],[w21,w9,w1,w164,w0,w2],[w21,w1,w7,w164,w0,w2],[w1,w3,w28,w0,w2,w75],[w1,w3,w28,w0,w58,w2],[w21,w5,w3,w28,w0,w2],[w21,w9,w1,w28,w0,w2],[w21,w1,w7,w28,w0,w2],[w12,w3,w28,w4,w0,w2],[w5,w3,w28,w4,w0,w2],[w9,w1,w28,w4,w0,w2],[w1,w7,w28,w4,w0,w2],[w340,w1,w3,w4,w0,w2],[w12,w3,w28,w0,w2],[w1,w3,w28,w0,w2,w13],[w5,w1,w3,w28,w0,w2],[w5,w3,w28,w0,w2],[w1,w28,w0,w25,w2],[w9,w1,w3,w28,w0,w2],[w9,w1,w28,w0,w2],[w1,w7,w3,w28,w0,w2],[w1,w7,w28,w0,w2],[w35,w1,w3,w28,w0,w2],[w23,w1,w28,w0,w2],[w1,w3,w28,w0,w2,w438],[w340,w1,w3,w28,w0,w2],[w1,w3,w28,w0,w2,w20],[w14,w1,w3,w28,w0,w2],[w1,w3,w258,w0,w2],[w153,w9,w1,w4,w0,w2],[w153,w1,w7,w4,w0,w2],[w153,w1,w3,w0,w26,w2],[w153,w8,w1,w3,w0,w2],[w21,w1,w7,w4,w0,w75],[w21,w1,w256,w4,w0,w2],[w1,w4,w0,w25,w2,w75],[w9,w1,w4,w0,w2,w75],[w1,w7,w3,w4,w0,w75],[w1,w7,w4,w0,w75],[w1,w256,w4,w0,w2],[w8,w1,w3,w0,w2,w75],[w14,w1,w3,w4,w0,w75],[w1,w439,w4,w0,w2],[w1,w3,w440,w0,w2],[w259,w9,w1,w4,w0,w2],[w259,w8,w1,w3,w0,w2],[w21,w1,w7,w4,w0,w58],[w1,w4,w0,w58,w25,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_16 : LevelN true s10_T 5 s10_d_5_16 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 281 [11736129059773734683,11905533754515734212,15307440323042595807,9629504264610903141,4463547937749447647,12144470825642772895,17572954752643460436,16078398247425560058,1174870930572423940,17583424182050555103,17465045057290063949,16086943564167147597,13382451650439804420,5617996382938877433,2446792838504308624,16080023031119545567,18376058534051851524,16078217842521997645,5616228631824954132,1504045380220018513,12878533537580937224,5618092889085370227,16109461560477671329,12950997084707618564,16113965160036650489,5616293161812753156,2267458293718114081,1504170333086547143,8074443373849474931,12849136916757746911,1504027788065197566,5617979186118713127,16102172002232432545,16070182637809824292,16083002913593356836,18034192252747604627,16076536695668817997,17686284406213252356,9773620041390195277,9764452674553480888,4524044904818691578,17420572049673231189,2892682099634971213,2768909886557599518,16069780978304081784,15154032508675161636,9657088762109244639,323876175]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_17 : List (List Nat) := [[w9,w1,w4,w0,w58,w2],[w1,w7,w3,w4,w0,w58],[w1,w7,w4,w0,w58,w2],[w1,w7,w4,w0,w58],[w35,w1,w3,w4,w0,w58],[w23,w1,w4,w0,w58,w2],[w1,w3,w0,w58,w26,w2],[w8,w1,w3,w0,w58,w2],[w1,w3,w4,w0,w58,w20],[w14,w1,w3,w4,w0,w58],[w21,w31,w1,w7,w4,w2],[w21,w9,w12,w4,w0,w2],[w21,w12,w7,w4,w0,w2],[w21,w12,w3,w0,w26,w2],[w21,w8,w12,w3,w0,w2],[w21,w1,w7,w4,w0,w13],[w21,w1,w39,w4,w0,w2],[w21,w5,w1,w7,w4,w0],[w21,w140,w3,w4,w0,w2],[w5,w140,w3,w4,w0,w2],[w21,w5,w4,w0,w25,w2],[w21,w9,w5,w4,w0,w2],[w21,w5,w7,w3,w4,w0],[w21,w5,w7,w4,w0,w2],[w21,w5,w7,w4,w0],[w35,w21,w5,w3,w4,w0],[w21,w23,w5,w4,w0,w2],[w21,w5,w3,w0,w26,w2],[w21,w8,w5,w3,w0,w2],[w21,w5,w3,w4,w0,w20],[w21,w14,w5,w3,w4,w0],[w21,w1,w4,w0,w29,w2],[w21,w18,w1,w4,w0,w2],[w21,w1,w4,w0,w16,w2],[w21,w9,w1,w26,w2],[w21,w9,w1,w4,w2,w20],[w1,w3,w341,w4,w0,w2],[w1,w7,w341,w4,w0,w2],[w197,w1,w7,w4,w0,w2],[w21,w1,w4,w0,w11,w2],[w21,w1,w7,w0,w26,w2],[w21,w8,w1,w7,w0,w2],[w644,w1,w3,w4,w0,w2],[w21,w95,w3,w4,w0,w2],[w21,w1,w4,w0,w37,w2],[w21,w1,w4,w37,w2],[w21,w8,w23,w1,w0,w2],[w21,w30,w1,w3,w0,w2],[w21,w30,w3,w0,w2],[w21,w14,w1,w3,w26,w2],[w21,w1,w17,w3,w0,w2],[w21,w17,w3,w0,w2],[w21,w8,w1,w3,w2,w20],[w645,w1,w3,w4,w0,w2],[w21,w93,w3,w4,w0,w2],[w21,w1,w77,w4,w0,w2],[w21,w1,w3,w4,w83,w2],[w21,w57,w3,w4,w0,w2],[w21,w1,w27,w4,w0,w2],[w21,w48,w3,w4,w0,w2],[w167,w1,w4,w0,w2],[w168,w1,w4,w0,w2],[w64,w12,w1,w4,w0,w2],[w64,w1,w4,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_17 : LevelN true s10_T 5 s10_d_5_17 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 273 [12744999673038779615,16083284416324578807,17668992718245024308,16080452072161356093,4464532739119249204,4464513423391383471,5618580144924782922,1292907994850130083,18055296645376718047,16076536730297020493,18231942775756946436,351256847877070744,351231627855453970,17531949320824376830,93996445346319857,15226103219227792607,18338903098391676127,16104957990810890317,5616749459573436948,4962778008356446020,16087225050366694646,16070055107296032580,7227698017356084548,17385266139289437407,17402276168134009933,17948215641586529101,2009535557106885197,17452820206714492127,12776134672767775565,17957223846015935711,8645145129843672141,16119594662418395035,16112705523215350852,16103416372420016692,4962691371444941124,18164388986063025550,16083284426730974525,5618928764802954308,4962778008106884931,16092291630280723467,5620286586232893780,2688079120764367057,826259026105160167,3099414287923564023,14573077907857757407,14573069714866390239,4295153448290410459,12992313314908329183,17959187898686784735,10391176265875446333,4465958181554937630,2656917090908561327,16105802420261351856,17415616794881088068,1974069727758105133,17992125922908244811,830155430995937837,16110868942546067230,770230320546]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_18 : List (List Nat) := [[w24,w64,w1,w4,w0,w2],[w5,w64,w1,w4,w0,w2],[w64,w1,w51,w4,w0,w2],[w41,w64,w1,w4,w0,w2],[w66,w1,w7,w4,w0,w2],[w66,w12,w1,w3,w0,w2],[w66,w1,w3,w0,w2,w13],[w24,w66,w1,w3,w0,w2],[w5,w66,w1,w3,w0,w2],[w66,w1,w7,w3,w0,w2],[w66,w1,w7,w0,w2],[w35,w66,w1,w3,w0,w2],[w23,w66,w1,w0,w2],[w5,w1,w3,w4,w0,w298],[w1,w278,w4,w0,w2],[w1,w112,w3,w4,w0,w13],[w5,w1,w112,w3,w4,w0],[w167,w1,w112,w4,w0,w2],[w646,w1,w112,w4,w0,w2],[w1,w112,w7,w4,w0,w2],[w23,w1,w112,w4,w0,w2],[w40,w31,w1,w3,w0,w2],[w31,w1,w7,w4,w0,w13],[w31,w1,w39,w4,w0,w2],[w55,w31,w1,w3,w4,w2],[w31,w1,w43,w4,w0,w2],[w31,w1,w3,w42,w0,w2],[w31,w1,w3,w4,w33,w2],[w31,w5,w1,w7,w4,w0],[w1,w3,w156,w4,w0,w2],[w31,w1,w3,w4,w11,w2],[w1,w7,w156,w4,w0,w2],[w1,w156,w4,w0,w2],[w31,w1,w7,w4,w11,w2],[w31,w1,w4,w11,w2],[w647,w1,w3,w4,w0,w2],[w310,w1,w4,w0,w2],[w31,w3,w4,w148,w0,w2],[w265,w31,w3,w4,w0,w2],[w648,w1,w3,w4,w0,w2],[w31,w1,w77,w4,w0,w2],[w12,w3,w42,w0,w2],[w12,w3,w4,w0,w59,w2],[w24,w9,w12,w4,w0,w2],[w24,w8,w12,w3,w0,w2],[w24,w9,w1,w4,w0,w2],[w24,w8,w1,w3,w0,w2],[w8,w479,w1,w3,w0,w2],[w1,w3,w204,w0,w54,w2],[w9,w12,w1,w204,w0,w2],[w12,w1,w7,w204,w0,w2],[w441,w12,w1,w3,w0,w2],[w12,w1,w3,w0,w129,w2],[w190,w12,w1,w3,w0,w2],[w40,w1,w3,w0,w54,w2],[w40,w217,w1,w3,w0,w2],[w40,w5,w1,w3,w0,w2],[w40,w12,w3,w0,w2,w13],[w9,w40,w12,w1,w0,w2],[w40,w12,w1,w7,w0,w2],[w1,w3,w4,w0,w129,w2],[w9,w40,w1,w4,w0,w2],[w40,w1,w7,w4,w0,w2],[w40,w1,w3,w0,w129,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_18 : LevelN true s10_T 5 s10_d_5_18 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 241 [17894173120520106763,13736787439625811277,16127940865864032048,16081027347336002900,5616218560339631956,919613018766368534,3913049066809150960,12876552972819291979,12953674908762813108,17416938047063060482,13066063292025801517,16076493826550527153,6001944488335857236,10758526989361374431,15370216347572593887,1961710023890304815,5616467556801860831,13064367106477225973,18042791383968802015,3111408333129213261,17578223205414036703,13431105687932613343,5419604908922590527,16124379737894343647,7268611638682760292,5618351445346480854,17564895431560476086,13129475102896249645,9860154159609823282,7268632110945422842,8421571207739362813,1082154942639124656,3985109948997533656,5305510515283393103,5617243138821513036,7238656021214508631,8421575547501722484,16106928317526932342,8596802206203578740,17956]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_19 : List (List Nat) := [[w1,w3,w0,w129,w2],[w190,w1,w3,w0,w2],[w40,w1,w649,w3,w0,w2],[w40,w1,w3,w0,w2,w13],[w40,w1,w73,w3,w0,w2],[w40,w1,w0,w25,w2],[w9,w40,w1,w3,w0,w2],[w9,w40,w1,w0,w2],[w40,w1,w7,w3,w0,w2],[w40,w1,w7,w0,w2],[w35,w40,w1,w3,w0,w2],[w23,w40,w1,w0,w2],[w40,w1,w3,w32,w0,w2],[w40,w1,w3,w0,w2,w20],[w61,w40,w1,w3,w0,w2],[w14,w40,w1,w3,w0,w2],[w5,w1,w3,w4,w0,w54],[w1,w3,w4,w0,w54,w13],[w1,w4,w0,w54,w25,w2],[w1,w4,w54,w25,w2],[w9,w1,w4,w0,w54,w2],[w1,w7,w4,w0,w54,w2],[w23,w1,w4,w0,w54,w2],[w1,w3,w0,w54,w26,w2],[w8,w1,w3,w0,w54,w2],[w1,w3,w0,w54,w650,w2],[w190,w1,w3,w0,w54,w2],[w1,w3,w4,w32,w54,w2],[w14,w1,w3,w4,w54,w2],[w276,w12,w1,w4,w0,w2],[w651,w12,w1,w3,w0,w2],[w5,w12,w3,w4,w0,w13],[w5,w12,w1,w7,w4,w0],[w9,w5,w12,w1,w4,w0],[w5,w12,w1,w3,w0,w26],[w8,w5,w12,w1,w3,w0],[w9,w5,w1,w4,w0,w2],[w5,w1,w7,w4,w0,w2],[w5,w1,w7,w4,w0],[w8,w5,w1,w3,w0,w2],[w5,w1,w3,w4,w0,w20],[w14,w5,w1,w3,w4,w0],[w89,w1,w3,w4,w0,w2],[w12,w1,w7,w4,w0,w13],[w12,w1,w39,w4,w0,w2],[w89,w1,w3,w4,w0,w13],[w89,w1,w3,w4,w0],[w9,w12,w1,w4,w0,w13],[w12,w1,w39,w4,w0,w13],[w12,w1,w3,w0,w26,w13],[w8,w12,w1,w3,w0,w13],[w89,w12,w3,w4,w0,w2],[w89,w3,w4,w0,w2],[w12,w4,w0,w25,w2,w13],[w9,w12,w4,w0,w2,w13],[w8,w12,w3,w0,w2,w13],[w55,w12,w3,w4,w0,w2],[w1,w3,w652,w4,w0,w2],[w12,w3,w178,w4,w0,w2],[w9,w12,w1,w4,w0,w2],[w166,w12,w1,w3,w0,w2],[w8,w12,w1,w0,w25,w2],[w12,w1,w4,w0,w29,w2],[w12,w1,w3,w4,w0,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_19 : LevelN true s10_T 5 s10_d_5_19 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 233 [8421651373748445030,3153069809660808700,8943915726146532575,8251965712729408735,12055555704610850015,16077415833793089323,18119352393661281668,8421668965759575885,8668856939089251839,9574502462316184799,17491265028907792248,13280546324777048141,15586385655979002807,16102383741404808415,16077413823896481808,8112354260283158544,10727547159346499063,4129223273235144450,5063735990474301277,17298571674664207583,17892227680723806029,17417483402096496119,6581101094403794765,14640628147930232031,16104143441043738102,17679030021051587283,6562577767952513357,11046755181386398767,17415206388802476925,18065055009849614314,1751331243097561901,12889064973790909663,18344532863574691322,16076247515806038349,5620374549126053524,5618369038966382378,17700518350345789242,16089758340457904717,6642233763060119460,17589812174367794399,9574602427600559149,13020070209439789086,11118814243031100918,508639]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_20 : List (List Nat) := [[w12,w1,w3,w4,w0,w16],[w18,w12,w1,w4,w0,w2],[w9,w12,w1,w4,w0,w113],[w9,w12,w1,w4,w0,w16],[w12,w1,w4,w0,w16,w2],[w12,w1,w4,w0,w16],[w9,w12,w1,w0,w26,w2],[w9,w8,w12,w1,w0,w2],[w12,w3,w47,w4,w0,w2],[w12,w7,w47,w4,w0,w2],[w45,w12,w7,w4,w0,w2],[w12,w1,w4,w0,w11,w2],[w12,w1,w7,w0,w26,w2],[w8,w12,w1,w7,w0,w2],[w12,w1,w7,w4,w0,w2],[w12,w1,w4,w0,w37,w2],[w8,w23,w12,w1,w0,w2],[w23,w12,w1,w4,w32,w0],[w61,w23,w12,w1,w4,w0],[w1,w3,w4,w416,w0,w2],[w12,w3,w4,w124,w0,w2],[w165,w12,w1,w4,w0,w2],[w8,w12,w1,w3,w0,w2],[w220,w12,w1,w3,w0,w2],[w220,w1,w3,w0,w2],[w30,w12,w1,w3,w0,w2],[w30,w12,w3,w0,w2],[w12,w1,w191,w3,w0,w2],[w1,w191,w3,w0,w2],[w98,w8,w12,w3,w0,w2],[w12,w1,w17,w3,w0,w2],[w19,w8,w12,w3,w0,w2],[w12,w1,w77,w4,w0,w2],[w12,w3,w4,w0,w117,w2],[w65,w12,w1,w4,w0,w2],[w67,w12,w1,w3,w0,w2],[w433,w1,w3,w4,w0,w2],[w12,w1,w27,w4,w0,w2],[w1,w144,w3,w4,w0,w2],[w12,w52,w3,w4,w0,w2],[w12,w1,w131,w4,w0,w2],[w12,w1,w3,w154,w0,w2],[w12,w48,w3,w4,w0,w2],[w1,w43,w4,w0,w13],[w1,w3,w4,w0,w59,w13],[w24,w9,w1,w4,w0,w13],[w24,w8,w1,w3,w0,w13],[w5,w1,w7,w4,w0,w13],[w5,w1,w39,w4,w0,w2],[w5,w4,w0,w25,w2,w13],[w9,w5,w4,w0,w2,w13],[w5,w7,w3,w4,w0,w13],[w5,w7,w4,w0,w13],[w8,w5,w3,w0,w2,w13],[w14,w5,w3,w4,w0,w13],[w55,w5,w3,w4,w0,w2],[w9,w1,w4,w0,w2,w13],[w166,w1,w3,w0,w2,w13],[w127,w1,w3,w4,w0,w13],[w442,w1,w3,w4,w0,w2],[w1,w73,w7,w4,w0,w13],[w8,w1,w0,w25,w2,w13],[w1,w4,w0,w25,w13,w20],[w14,w1,w4,w0,w25,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_20 : LevelN true s10_T 5 s10_d_5_20 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 265 [16076595362319753011,17916691079465784708,13559761486785522253,7268752821380767532,16084410313938980351,5617155175858698612,11518850995501921210,10614407850662571512,18349036910518510815,16076528991051184717,16114809596473708196,16133949926119699380,12631275296588168738,17632319178625906877,16090022258111650125,8885027804939224500,18384502882137847007,11598656004391493610,16104805057539100144,17308141696320403620,949682917173201485,17425235903810024671,17446368832813195805,18074284468657867849,13033183460441699149,11931406685601153526,15802564521283555834,16092010131413211931,5617032031238600084,5302078196973576059,7606708273807227289,10721299260140026262,5617329258511570367,3310200561048711147,16116216967125589821,6714287864545580242,1644622649206562587,5618710361422811871,16076649238390562760,15623795564832750980,16116289273551397414,16095782467332337860,18026869127620981188,5617514639198240045,6651245364563468092,14186242534358172895,17853640463876065447,808335285319322701,14186148850153735391,18141871130090830987,16135357317286710349,12613823883659644868,12161350687]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_21 : List (List Nat) := [[w55,w1,w4,w0,w25,w2],[w1,w4,w0,w29,w2,w13],[w1,w4,w0,w29,w13],[w1,w4,w0,w219,w2,w13],[w1,w4,w0,w219,w2],[w18,w1,w3,w4,w0,w13],[w9,w1,w7,w4,w0,w13],[w35,w9,w1,w4,w0,w13],[w18,w9,w1,w4,w0,w13],[w18,w1,w4,w0,w2,w13],[w18,w1,w4,w0,w13],[w94,w9,w1,w4,w0,w13],[w1,w4,w0,w16,w2,w13],[w182,w1,w4,w0,w2,w13],[w182,w1,w4,w0,w2],[w1,w4,w0,w183,w2,w13],[w1,w4,w0,w183,w2],[w9,w1,w0,w26,w2,w13],[w9,w8,w1,w0,w2,w13],[w9,w1,w480,w4,w0,w2],[w9,w1,w4,w0,w13,w20],[w9,w14,w1,w4,w0,w13],[w9,w55,w1,w4,w0,w2],[w1,w3,w4,w0,w11,w13],[w1,w7,w39,w4,w0,w13],[w8,w1,w7,w3,w0,w13],[w1,w4,w0,w11,w2,w13],[w85,w1,w7,w4,w0,w2],[w85,w1,w4,w0,w2],[w8,w1,w7,w0,w2,w13],[w1,w7,w4,w32,w0,w13],[w14,w1,w7,w4,w0,w13],[w55,w1,w7,w4,w0,w2],[w132,w1,w7,w4,w0,w13],[w1,w7,w47,w4,w0,w13],[w45,w1,w7,w4,w0,w13],[w104,w1,w7,w4,w0,w13],[w1,w122,w7,w4,w0,w13],[w147,w1,w7,w4,w0,w13],[w1,w174,w7,w4,w0,w13],[w1,w7,w4,w0,w11,w13],[w1,w4,w0,w11,w13],[w18,w1,w7,w4,w0,w13],[w69,w1,w7,w4,w0,w13],[w85,w1,w7,w4,w0,w13],[w85,w1,w7,w4,w0],[w85,w1,w4,w0,w13],[w1,w7,w72,w4,w0,w13],[w1,w7,w0,w26,w13],[w8,w1,w7,w4,w0,w13],[w8,w1,w7,w0,w13],[w1,w7,w4,w222,w0,w13],[w55,w1,w7,w4,w0,w13],[w1,w7,w4,w0,w13],[w1,w3,w4,w0,w81,w13],[w35,w8,w1,w3,w0,w13],[w1,w4,w0,w37,w2,w13],[w1,w244,w4,w0,w2],[w8,w23,w1,w0,w2,w13],[w14,w23,w1,w4,w0,w13],[w55,w23,w1,w4,w0,w2],[w1,w3,w4,w0,w120,w2],[w8,w1,w39,w3,w0,w2],[w1,w4,w0,w120,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_21 : LevelN true s10_T 5 s10_d_5_21 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 338 [11880281747009625939,18289926579838275062,4345400476303314253,14965227554423567647,6536820742267158007,18180456788236563743,17677425541848626156,17854473302169120077,15339116629551582541,5617331100202168505,18290490059528318909,16104306216293887309,17852520573575230660,17430302181684907341,16076455659017305186,5616969698579165410,17412287380034187036,17522955660349348941,16086380616682831181,13034788460631552228,17574417193674479552,16491996423000718669,16492001850268995062,5617319027892178423,17896149190838037422,6306584175645781069,16492144786951080055,16492037034901561230,17934705342648569335,16492036765628689997,12298853363245614905,17578920639798047967,17645003798078246733,5618940120747847509,17644979430096166767,13784950926155402745,5618438306278538575,10727538363469193094,18396640380551187961,13980825879630054879,4638130397815590391,13640829351459358175,16104975583013744559,6155380526944332037,17871936502870828936,8629000203544158020,16167356438998972280,17243702525013548536,17645004049350635279,3363924645060103679,11530867892794103263,17804382311160288735,16134984214836613933,6769198173459969988,423215623144005408,6771097193795313147,8982734982208675632,12752685639985286647,16136672924692838507,1576145455693678804,1575991025050972347,16132278662163783597,170572830321499413,17376540464997334799,12400063239352070493,13453138152170321203,90]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_22 : List (List Nat) := [[w8,w1,w39,w0,w2,w13],[w14,w1,w39,w4,w0,w13],[w1,w39,w4,w222,w0,w2],[w55,w1,w39,w4,w0,w2],[w1,w39,w47,w4,w0,w2],[w1,w39,w4,w0,w120,w2],[w1,w4,w0,w120,w2],[w653,w1,w39,w4,w0,w2],[w1,w39,w72,w4,w0,w2],[w1,w39,w0,w26,w2],[w8,w1,w39,w4,w0,w2],[w8,w1,w39,w0,w2],[w1,w39,w4,w32,w0,w2],[w14,w1,w39,w4,w0,w2],[w1,w4,w0,w444,w2,w13],[w8,w205,w1,w0,w2,w13],[w14,w205,w1,w4,w0,w13],[w55,w205,w1,w4,w0,w2],[w165,w1,w4,w0,w2,w13],[w8,w1,w3,w0,w2,w13],[w177,w1,w3,w4,w0,w13],[w654,w1,w3,w4,w0,w2],[w30,w1,w3,w0,w2,w13],[w14,w1,w3,w0,w26,w13],[w55,w1,w3,w0,w26,w2],[w55,w1,w3,w26,w2],[w17,w3,w4,w0,w2,w13],[w116,w3,w4,w0,w2,w13],[w8,w17,w3,w0,w2,w13],[w1,w17,w3,w0,w2,w13],[w17,w3,w0,w2,w13],[w8,w116,w3,w0,w2,w13],[w8,w1,w3,w0,w13,w20],[w8,w14,w1,w3,w0,w13],[w8,w55,w1,w3,w0,w2],[w65,w1,w4,w0,w2,w13],[w67,w1,w3,w0,w2,w13],[w14,w1,w3,w4,w0,w13],[w655,w1,w3,w4,w0,w2],[w1,w27,w3,w4,w0,w13],[w1,w27,w4,w0,w13],[w1,w3,w4,w223,w0,w2],[w18,w14,w1,w4,w0,w13],[w106,w14,w1,w4,w0,w13],[w1,w158,w3,w4,w0,w13],[w14,w1,w3,w4,w223,w0],[w1,w3,w4,w223,w0,w13],[w656,w1,w4,w0,w2,w13],[w283,w1,w3,w0,w2,w13],[w182,w55,w1,w4,w0,w2],[w657,w55,w1,w4,w0,w2],[w1,w192,w42,w0,w2],[w1,w192,w4,w0,w59,w2],[w24,w346,w1,w4,w0,w2],[w24,w8,w1,w192,w0,w2],[w1,w43,w193,w0,w2],[w1,w43,w42,w0,w2],[w1,w43,w4,w0,w59,w2],[w1,w43,w4,w361,w0,w2],[w24,w142,w1,w4,w0,w2],[w24,w8,w1,w43,w0,w2],[w8,w1,w43,w3,w0,w2],[w5,w1,w43,w4,w0,w2],[w5,w1,w43,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_22 : LevelN true s10_T 5 s10_d_5_22 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 269 [16085371058411283935,16092357979892986405,17645912426210894629,13746484933942010461,1962787847429840369,4395543345611023839,1955457219904346907,12321899492879490843,2728912353580937651,4463346669335918541,18073611554445975420,278959096314659165,16103511406907758047,242617894911734293,16078147469587764447,12268386885199328228,17595948522180457951,5863110863168198669,14638351773118678239,4854303386077715955,14721691464559310303,18439108439208944863,2728902501850902877,9465993802564132340,14186336160618836959,16105257071680672242,16076502530419193653,16116471973656000565,16123834379301290724,18037897459935342836,12143903273058786861,16088566913551775199,18092612805245925860,17536444993384735581,17344343970333869535,3121660816116400989,2728954006657457653,8655920755294162429,5928389863106758111,6769268539045653251,1093024912734358308,1945585214965439992,9675385081738642911,5034772824871788456,17415622369277080439,5034851758814225501,5034756437309677049,4463668142692773370,16124115899683664539,3397]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_23 : List (List Nat) := [[w1,w4,w0,w348,w2],[w142,w1,w4,w0,w2],[w1,w43,w72,w4,w0,w2],[w1,w43,w0,w26,w2],[w8,w1,w43,w4,w0,w2],[w8,w1,w43,w0,w2],[w1,w43,w4,w32,w0,w2],[w14,w1,w43,w4,w0,w2],[w1,w3,w193,w0,w59,w2],[w24,w9,w1,w193,w0,w2],[w24,w347,w1,w3,w0,w2],[w1,w3,w42,w0,w59,w2],[w1,w3,w42,w361,w0,w2],[w24,w9,w1,w42,w0,w2],[w24,w145,w1,w3,w0,w2],[w9,w1,w42,w4,w0,w2],[w5,w1,w3,w42,w0,w2],[w5,w3,w42,w0,w2],[w1,w73,w3,w42,w0,w2],[w1,w42,w0,w25,w2],[w9,w1,w3,w42,w0,w2],[w9,w1,w42,w0,w2],[w1,w7,w3,w42,w0,w2],[w1,w7,w42,w0,w2],[w23,w1,w42,w0,w2],[w1,w3,w0,w349,w2],[w145,w1,w3,w0,w2],[w1,w3,w42,w32,w0,w2],[w14,w1,w3,w42,w0,w2],[w5,w1,w3,w4,w0,w59],[w5,w3,w4,w0,w59,w2],[w1,w4,w0,w59,w25,w2],[w9,w1,w4,w0,w59,w2],[w1,w4,w0,w59,w658,w2],[w142,w1,w4,w0,w59,w2],[w1,w7,w4,w0,w59,w2],[w23,w1,w4,w0,w59,w2],[w1,w3,w0,w59,w26,w2],[w8,w1,w3,w0,w59,w2],[w1,w3,w0,w59,w659,w2],[w145,w1,w3,w0,w59,w2],[w24,w446,w1,w4,w0,w2],[w24,w445,w1,w3,w0,w2],[w24,w5,w1,w7,w4,w0],[w5,w89,w1,w3,w4,w0],[w24,w9,w5,w1,w4,w0],[w24,w5,w1,w3,w0,w26],[w24,w8,w5,w1,w3,w0],[w5,w89,w3,w4,w0,w2],[w24,w5,w4,w0,w25,w2],[w24,w9,w5,w4,w0,w2],[w24,w8,w5,w3,w0,w2],[w24,w14,w5,w3,w4,w0],[w1,w660,w3,w4,w0,w2],[w24,w166,w1,w3,w0,w2],[w1,w4,w0,w447,w2],[w24,w8,w1,w0,w25,w2],[w24,w1,w4,w0,w29,w2],[w24,w1,w3,w4,w0,w16],[w24,w184,w1,w4,w0,w2],[w184,w1,w4,w0,w2],[w24,w18,w1,w4,w0,w2],[w24,w9,w1,w4,w0,w113],[w24,w9,w1,w4,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_23 : LevelN true s10_T 5 s10_d_5_23 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 308 [5998590056592176103,17862084379349825333,386730929657215821,6771748482936475447,1981847726320902084,1953228728013545246,18394354356266779871,3699107976934589789,6151341377832557317,6768990939655257883,7232209245114326868,6187845451637552234,6187679139926138360,18263325686051954585,18110626816436597371,6771396639363482973,6187795736028856293,7340723627911110139,10799340492627568,17538670362642703583,17916830014444619357,7340771122631104093,12141713904570857334,3917567995171989035,7268708938058187946,6770148149032214014,6771806930667514726,18106123252242708246,7340644420108735837,3622546851139804937,16115671609370861399,17754842313736977253,12718922210671052381,386729330058589281,7698443916753629616,6187694309129969451,18435561899447378679,10245119974064245069,18416590969353487839,16128619453660251229,6770217420572193700,6187763704039595973,4968006058413155166,6768958160288769503,13452364095666118630,6770412032007397178,17568787385604779909,17415952880632569389,17537847312984577629,40269]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_24 : List (List Nat) := [[w24,w1,w4,w0,w16,w2],[w24,w1,w4,w0,w16],[w24,w9,w1,w0,w26,w2],[w24,w9,w8,w1,w0,w2],[w1,w7,w244,w4,w0,w2],[w24,w1,w4,w0,w11,w2],[w24,w8,w1,w7,w0,w2],[w24,w1,w4,w0,w37,w2],[w24,w8,w23,w1,w0,w2],[w24,w23,w1,w4,w32,w0],[w1,w3,w661,w4,w0,w2],[w24,w165,w1,w4,w0,w2],[w1,w3,w0,w448,w2],[w24,w30,w1,w3,w0,w2],[w24,w17,w3,w4,w0,w2],[w24,w194,w1,w3,w0,w2],[w194,w1,w3,w0,w2],[w24,w8,w17,w3,w0,w2],[w24,w1,w17,w3,w0,w2],[w24,w17,w3,w0,w2],[w24,w8,w116,w3,w0,w2],[w24,w65,w1,w4,w0,w2],[w24,w67,w1,w3,w0,w2],[w5,w3,w47,w4,w0,w2],[w104,w5,w1,w7,w4,w0],[w5,w201,w1,w7,w4,w0],[w1,w3,w4,w0,w662,w2],[w8,w201,w1,w3,w0,w2],[w103,w5,w1,w7,w4,w0],[w5,w199,w1,w7,w4,w0],[w1,w3,w4,w0,w663,w2],[w9,w199,w1,w4,w0,w2],[w199,w1,w7,w4,w0,w2],[w5,w3,w4,w0,w117,w2],[w5,w277,w1,w4,w0,w2],[w5,w287,w1,w3,w0,w2],[w157,w1,w3,w4,w33,w2],[w157,w5,w1,w7,w4,w0],[w9,w5,w1,w4,w33,w2],[w5,w1,w7,w4,w0,w33],[w8,w5,w1,w3,w33,w2],[w14,w5,w1,w3,w4,w33],[w1,w73,w3,w4,w33,w2],[w1,w4,w0,w33,w25,w2],[w9,w1,w3,w4,w33,w2],[w9,w1,w4,w0,w33,w2],[w9,w1,w4,w33,w2],[w1,w7,w4,w0,w33,w2],[w23,w1,w4,w0,w33,w2],[w1,w3,w72,w4,w33,w2],[w1,w3,w0,w33,w26,w2],[w8,w1,w3,w4,w33,w2],[w8,w1,w3,w0,w33,w2],[w8,w1,w3,w33,w2],[w1,w3,w4,w32,w33,w2],[w14,w1,w3,w4,w33,w2],[w5,w48,w3,w4,w0,w2],[w56,w88,w1,w3,w4,w2],[w56,w5,w1,w7,w4,w0],[w434,w5,w1,w4,w0,w2],[w449,w5,w1,w3,w0,w2],[w9,w5,w88,w1,w4,w2],[w5,w88,w1,w7,w4,w0],[w8,w5,w88,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_24 : LevelN true s10_T 5 s10_d_5_24 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 247 [7268718873890119468,7304267557680598527,18385065415747917279,16135638739398362973,6769602793451680976,1948747324812812087,6769106459266866672,6769884266686707973,13140929105627928695,8493783351312113483,17392328253378092536,16071224873717726991,13611249215486162789,16018726336577102576,17376540951882528223,18061233320389653858,845468000092282692,5034817684306482655,16112021609867664883,16135075803428682101,17493352204196890658,16123500186862344029,5619759921237980229,18407865144760917763,16102442344193656925,12901684029377346165,6769671747026705905,16093495480298102581,3887414753382283156,13133114299456315301,9646551169983962965,9646568762233904915,9646526087449206548,2908751989188353523,16093716578315853675,16075746064742611186,5732154199033903602,8299564041689914869,13775940089061858801,18124138189646648287,15590887262758350141,10799623513889998303,16138752601106615536,6769637975593447829,10799543112089067321,6770716685463215605,3665764474125934520,6769919450303821413,16093041925964554105,3312843787668945301,17500804799717040079,14510030195583299071,18353258098597745631,16094555816120934228,6772767185266670485,17572908504590966729,15293946]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_25 : List (List Nat) := [[w14,w5,w88,w1,w3,w4],[w1,w3,w664,w4,w0,w2],[w450,w1,w3,w4,w0,w2],[w5,w3,w178,w4,w0,w2],[w302,w5,w3,w4,w0,w2],[w166,w5,w1,w3,w0,w2],[w5,w1,w3,w4,w0,w299],[w127,w5,w1,w3,w4,w0],[w5,w1,w73,w7,w4,w0],[w8,w5,w1,w0,w25,w2],[w5,w1,w4,w0,w25,w20],[w14,w5,w1,w4,w0,w25],[w5,w1,w4,w0,w29,w2],[w5,w1,w4,w0,w29],[w18,w5,w1,w3,w4,w0],[w94,w5,w1,w3,w4,w0],[w9,w5,w1,w7,w4,w0],[w35,w9,w5,w1,w4,w0],[w18,w9,w5,w1,w4,w0],[w18,w5,w1,w4,w0,w2],[w18,w5,w1,w4,w0],[w94,w9,w5,w1,w4,w0],[w5,w1,w4,w0,w16,w2],[w9,w5,w1,w0,w26,w2],[w9,w8,w5,w1,w0,w2],[w9,w5,w1,w4,w0,w20],[w9,w14,w5,w1,w4,w0],[w45,w5,w3,w4,w0,w2],[w35,w5,w1,w7,w4,w0],[w5,w7,w3,w47,w4,w0],[w45,w5,w7,w3,w4,w0],[w5,w1,w3,w4,w0,w11],[w8,w5,w1,w7,w3,w0],[w5,w7,w47,w4,w0,w2],[w45,w5,w7,w4,w0,w2],[w5,w1,w4,w0,w11,w2],[w5,w1,w7,w0,w26,w2],[w8,w5,w1,w7,w0,w2],[w5,w1,w7,w51,w4,w0],[w41,w5,w1,w7,w4,w0],[w5,w1,w7,w4,w32,w0],[w5,w1,w7,w4,w0,w20],[w61,w5,w1,w7,w4,w0],[w14,w5,w1,w7,w4,w0],[w5,w1,w7,w257,w4,w0],[w5,w132,w1,w7,w4,w0],[w5,w1,w7,w47,w4,w0],[w5,w7,w47,w4,w0],[w45,w5,w1,w7,w4,w0],[w45,w5,w7,w4,w0],[w5,w1,w122,w7,w4,w0],[w147,w5,w1,w7,w4,w0],[w5,w1,w174,w7,w4,w0],[w5,w1,w7,w4,w0,w11],[w5,w1,w4,w0,w11],[w18,w5,w1,w7,w4,w0],[w69,w5,w1,w7,w4,w0],[w5,w1,w7,w72,w4,w0],[w5,w1,w7,w0,w26],[w8,w5,w1,w7,w4,w0],[w8,w5,w1,w7,w0],[w5,w1,w3,w4,w0,w81],[w35,w8,w5,w1,w3,w0],[w5,w1,w4,w0,w37,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_25 : LevelN true s10_T 5 s10_d_5_25 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 374 [17968787607105869279,1899942915284295153,1911179083898856927,9014340927400158687,17340512202376217567,6592590317694691933,1983237034150700511,17871373325552625119,15103188538513947453,4345404110025014775,14437962829870122207,14856800906545320927,3809777270122602331,6511630775722073598,5619370692032697567,17689307900402032538,11123319164542902333,16072091831277388767,17371473705080582163,13429154348326145101,17984245340969936351,14510026828321410125,3683379221118907791,18389568490851931103,12271737099587152477,12724321724791367135,6771113746594680304,6768985965001564138,9646608344808808203,15079422992367844638,18279859502894538519,16109725454723674429,4277849409810461379,16106344917005710047,11618714072250025141,17705303097614779359,10042454012996840285,5617309892500205050,17889175104520576892,16118732653407982365,13105331341793030789,16108271818571118006,17707227807439781555,11051258153556499293,17684364005425274749,12633480824062798685,6769127805723473341,6389462377469173532,3310514321786848735,17778008311261945854,14258198911683780570,16108318082684706293,5618739574044751813,8015384768455596879,14726203183840833015,6771935517424731615,15411313930521665500,3269036381667417584,420487663610746335,12393465390466195200,10799505866129081183,4773246976569204223,5502835501928766333,17637186110032631263,16130308314794789949,8673369586018417877,3312519614905882079,12961186270925676335,4921861288912240122,18362829197530588383,16077391008989445469,18277260391763276517,7952782884644539997,2584852184898592715,10258628092895059447,2584958837525681375,13717395905244315128,18295275021657761247,48109130566594141,16090620366717672283,16564058402306521795,6769162986136139199,18262070160665784298,16094491082350518120,3311260489968644597,8957085394821898083,18344814502667620111,16121828892144016477,6769725939277231684,2584976429878206270,16370020250241621498,4962881293486560735,2102353399]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_26 : List (List Nat) := [[w8,w23,w5,w1,w0,w2],[w23,w5,w1,w4,w0,w20],[w14,w23,w5,w1,w4,w0],[w1,w3,w4,w665,w0,w2],[w417,w1,w3,w4,w0,w2],[w5,w3,w4,w124,w0,w2],[w304,w5,w3,w4,w0,w2],[w165,w5,w1,w4,w0,w2],[w5,w1,w3,w4,w0,w295],[w177,w5,w1,w3,w4,w0],[w30,w5,w1,w3,w0,w2],[w30,w5,w3,w0,w2],[w5,w1,w3,w0,w26,w20],[w14,w5,w1,w3,w0,w26],[w98,w8,w5,w3,w0,w2],[w5,w1,w17,w3,w0,w2],[w19,w8,w5,w3,w0,w2],[w8,w5,w1,w3,w0,w20],[w8,w14,w5,w1,w3,w0],[w5,w1,w77,w4,w0,w2],[w303,w5,w3,w4,w0,w2],[w65,w5,w1,w4,w0,w2],[w67,w5,w1,w3,w0,w2],[w5,w1,w27,w4,w0,w2],[w14,w5,w1,w3,w4,w20],[w5,w1,w144,w3,w4,w0],[w1,w144,w3,w4,w0,w20],[w5,w1,w27,w3,w4,w0],[w5,w1,w27,w4,w0,w20],[w5,w1,w27,w4,w0],[w162,w5,w1,w4,w0,w20],[w5,w101,w3,w4,w0,w2],[w5,w1,w131,w4,w0,w2],[w5,w1,w3,w154,w0,w2],[w5,w78,w3,w4,w0,w2],[w14,w5,w48,w3,w4,w0],[w14,w5,w78,w3,w4,w0],[w18,w14,w5,w1,w4,w0],[w106,w14,w5,w1,w4,w0],[w5,w1,w158,w3,w4,w0],[w1,w7,w178,w4,w0,w2],[w212,w1,w3,w178,w0,w2],[w1,w3,w666,w4,w0,w2],[w1,w3,w288,w0,w2],[w1,w3,w456,w4,w0,w2],[w302,w1,w7,w4,w0,w2],[w18,w1,w4,w0,w2],[w1,w4,w0,w16,w2],[w1,w667,w3,w0,w2],[w166,w1,w7,w0,w2],[w436,w1,w3,w4,w0,w2],[w1,w27,w4,w0,w2],[w1,w464,w3,w4,w0,w2],[w18,w127,w1,w4,w0,w2],[w127,w1,w7,w4,w0,w2],[w127,w1,w7,w4,w0],[w1,w17,w0,w25,w2],[w8,w1,w25,w2,w20],[w8,w1,w0,w29,w2],[w57,w1,w4,w0,w25,w2],[w14,w1,w4,w25,w2,w20],[w1,w4,w0,w29,w2,w20],[w1,w4,w0,w29,w20],[w1,w4,w0,w11,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_26 : LevelN true s10_T 5 s10_d_5_26 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 312 [17344371378886750943,9061873547208543069,2265149138428452343,18223216804092437983,11093297256976084573,296673413720045023,15721898066857792735,17415903500661906928,13499907072478632285,16108071802033790811,17717037092815876341,11952301579384610297,6769149889978060286,6772603634216492963,17998346942667610473,17961726474794778461,6769339032122903133,18227720717843952122,2584810643601070941,13105220472649231871,16074259624873901562,16131715693688066867,17248215412563113267,18289363458468083167,15267047971674341165,6771119798205304304,18299778496160194479,16121582576591668029,18281764480741718579,16082475155604836461,15867271242533091253,3737938478836440567,16070037471540148190,7234430070882942869,8360615204662664998,17888418599846933739,12732796766456352093,15200427959901471185,816591941691548895,12806379282012320523,14186057369459471297,4463070755604291066,6142832236782623508,5983970017896778523,16076537824340674271,17983632751188980291,4366679709520481357,7922895001809716959,15874608185450094432,1048072548106151391,1264257641563621087,3110580191738922719,495197335530161375,13260531405330345467,6631232916820067508,7924091099943864031,4412951782243371984,18208812732675524319,3168571367864651885,1531]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_27 : List (List Nat) := [[w1,w4,w0,w11,w2],[w1,w48,w4,w0,w25,w2],[w18,w14,w1,w4,w0,w2],[w14,w1,w4,w0,w29,w2],[w14,w1,w4,w0,w29],[w335,w1,w4,w0,w29,w2],[w1,w4,w0,w29,w451,w2],[w452,w1,w4,w0,w29,w2],[w336,w1,w4,w0,w29,w2],[w1,w4,w0,w29,w11,w2],[w18,w1,w4,w0,w29,w2],[w1,w481,w3,w4,w0,w2],[w1,w91,w7,w4,w0,w2],[w263,w1,w3,w0,w2],[w1,w3,w4,w0,w186],[w115,w1,w3,w4,w0,w2],[w115,w1,w3,w4,w0],[w150,w1,w7,w4,w0,w2],[w1,w175,w3,w4,w0,w2],[w18,w8,w1,w3,w0,w2],[w238,w1,w3,w4,w0,w2],[w1,w239,w3,w4,w0,w2],[w94,w8,w1,w3,w0,w2],[w1,w3,w4,w0,w221,w2],[w1,w7,w4,w0,w16,w2],[w1,w7,w4,w0,w16],[w35,w1,w4,w0,w16,w2],[w108,w1,w3,w0,w2],[w9,w1,w47,w4,w0,w2],[w9,w45,w1,w4,w0,w2],[w9,w1,w4,w0,w11,w2],[w9,w1,w4,w11,w2],[w9,w8,w1,w7,w0,w2],[w9,w1,w95,w4,w0,w2],[w9,w114,w1,w4,w0,w2],[w9,w1,w4,w0,w81,w2],[w9,w1,w4,w81,w2],[w35,w9,w8,w1,w0,w2],[w9,w1,w17,w3,w0,w2],[w102,w9,w8,w1,w0,w2],[w9,w1,w351,w0,w2],[w9,w1,w4,w0,w2,w668],[w9,w1,w4,w0,w473,w2],[w134,w1,w91,w4,w0,w2],[w134,w1,w4,w0,w16,w2],[w134,w9,w8,w1,w0,w2],[w18,w1,w91,w4,w0,w2],[w9,w669,w1,w4,w0,w2],[w9,w1,w481,w4,w0,w2],[w670,w9,w1,w4,w0,w2],[w9,w1,w4,w0,w2,w135],[w9,w1,w4,w0,w135],[w9,w1,w4,w0,w86,w2],[w9,w1,w4,w0,w86],[w109,w150,w1,w4,w0,w2],[w109,w1,w4,w0,w16,w2],[w109,w9,w8,w1,w0,w2],[w102,w150,w1,w4,w0,w2],[w18,w150,w1,w4,w0,w2],[w9,w263,w1,w4,w0,w2],[w9,w263,w1,w0,w2],[w9,w1,w4,w0,w2,w186],[w9,w1,w4,w0,w186],[w9,w115,w1,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_27 : LevelN true s10_T 5 s10_d_5_27 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 309 [18424027258281467787,4181274817519655245,17324784263919039667,13786375167733231093,4463092379029630450,15375215490077764445,12760632110592835067,7731327533594369796,13161171009173603295,17801592067997954138,5453980051351499837,807042316388888051,1648048564412421855,16082548575819997814,2355913081204208869,7921885486253875423,16084802999013996641,7923392276154153027,7921923628624725633,18105560236993409953,5983967998519247213,5482815659527834395,1648048268689342532,15090982571232932538,1648283850963465525,7922733324033962805,16104113588412554129,4467033027617536165,3883296905227006164,4463545747260235547,17632043744529539060,82999071278367341,2801011028727284144,16082678484276952562,815553885356426022,807312972613464243,16076516334838484467,5616845608920920915,15236361381443662010,1965044920861646645,2801118494152206047,4786757023829224946,7923281861113783519,18169455056723505282,7923926359928197741,792647969248644034,13629827024666044127,16082548562182797552,531675813]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_28 : List (List Nat) := [[w9,w115,w1,w4,w0],[w9,w1,w269,w4,w0,w2],[w9,w482,w1,w4,w0,w2],[w9,w1,w4,w0,w2,w483],[w9,w1,w4,w0,w290,w2],[w102,w1,w4,w0,w16,w2],[w41,w102,w9,w1,w0,w2],[w9,w1,w175,w4,w0,w2],[w9,w224,w1,w4,w0,w2],[w18,w1,w4,w0,w2,w113],[w18,w1,w4,w0,w16,w2],[w18,w1,w4,w0,w16],[w18,w9,w8,w1,w0,w2],[w18,w1,w175,w4,w0,w2],[w18,w224,w1,w4,w0,w2],[w18,w1,w4,w0,w11,w2],[w18,w1,w4,w11,w2],[w18,w1,w0,w26,w2],[w18,w8,w1,w4,w0,w2],[w18,w8,w1,w0,w2],[w18,w1,w51,w4,w0,w2],[w41,w18,w1,w4,w0,w2],[w18,w1,w4,w0,w2,w20],[w9,w311,w1,w4,w0,w2],[w9,w238,w1,w4,w0,w2],[w9,w1,w671,w4,w0,w2],[w9,w1,w239,w4,w0,w2],[w9,w312,w1,w4,w0,w2],[w94,w1,w4,w0,w16,w2],[w94,w9,w8,w1,w0,w2],[w9,w1,w4,w0,w221,w2],[w300,w9,w1,w4,w0,w2],[w108,w9,w1,w4,w0,w2],[w108,w9,w1,w0,w2],[w1,w4,w0,w16,w221,w2],[w300,w1,w4,w0,w16,w2],[w1,w0,w16,w26,w2],[w8,w1,w4,w0,w16,w2],[w8,w1,w0,w16,w2],[w1,w0,w16,w285,w2],[w108,w1,w4,w0,w16,w2],[w108,w1,w0,w16,w2],[w1,w51,w4,w0,w16,w2],[w41,w1,w4,w0,w16,w2],[w1,w4,w0,w16,w2,w20],[w1,w4,w0,w16,w20],[w14,w1,w4,w0,w16,w2],[w14,w1,w4,w0,w16],[w9,w30,w1,w0,w2],[w9,w110,w1,w4,w0,w2],[w139,w9,w1,w4,w0,w2],[w9,w8,w1,w51,w0,w2],[w41,w9,w8,w1,w0,w2],[w98,w9,w8,w1,w0,w2],[w9,w1,w17,w0,w2],[w19,w9,w8,w1,w0,w2],[w9,w110,w8,w1,w0,w2],[w139,w9,w8,w1,w0,w2],[w9,w1,w4,w148,w0,w2],[w9,w265,w1,w4,w0,w2],[w41,w9,w1,w51,w0,w2],[w9,w1,w4,w0,w225,w2],[w41,w270,w1,w4,w0,w2],[w270,w1,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_28 : LevelN true s10_T 5 s10_d_5_28 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 314 [16114563297209656799,16072188657132419878,12245320421112410336,49551899651738368,12697581455587357107,17417978181191594416,806342187107427181,1948707811161792283,7922040749985307403,7922033829833808707,12276240585683049458,7164648323597852443,7922952360353347295,16122127970010602385,5617308912592207269,16140142363738577844,7922316289361886885,7922026057570405219,1030745635273498499,10623411325424870879,14626094957911954399,7925301661703302640,7922034811250625299,3953879770499772467,16123851980298961083,3110592278850178643,16081450805532702431,7132475713418817635,15730499756225912620,16081444208463722207,12682829105197874998,7922607663435788992,5616235793749303044,14173075073911873530,5142531009154412018,16081258172952480512,805030575369744966,8493537444035485451,1955527544538312885,17393991419688077023,7922641806060110957,12918258645024312116,3777945347175894512,16191113420264901387,3954005913869857203,16409761600826634255,6769953535742463473,17380926352538394379,5106828294641910893,17959398307059856314,16112071527207240557,16110958066339280100,16071173197158808390,24190027368888646,5814343967065464127,194276389292853]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_29 : List (List Nat) := [[w41,w180,w1,w4,w0,w2],[w180,w1,w4,w0,w2],[w9,w1,w93,w4,w0,w2],[w9,w121,w1,w4,w0,w2],[w9,w1,w4,w0,w83,w2],[w1,w4,w0,w37,w2,w20],[w9,w74,w1,w4,w0,w2],[w9,w57,w1,w4,w0,w2],[w9,w1,w484,w4,w0,w2],[w9,w14,w1,w4,w2,w20],[w9,w1,w48,w4,w0,w2],[w9,w78,w1,w4,w0,w2],[w9,w1,w226,w4,w0,w2],[w1,w7,w47,w4,w0,w2],[w196,w1,w3,w4,w0,w2],[w8,w1,w3,w47,w0,w2],[w1,w7,w3,w71,w0,w2],[w1,w3,w71,w0,w2],[w1,w3,w4,w0,w246,w2],[w45,w1,w7,w4,w0,w2],[w8,w45,w1,w3,w0,w2],[w1,w95,w7,w4,w0,w2],[w114,w1,w7,w4,w0,w2],[w1,w7,w4,w0,w81,w2],[w35,w1,w4,w0,w11,w2],[w35,w8,w1,w7,w0,w2],[w8,w1,w7,w3,w11,w2],[w128,w1,w3,w4,w0,w2],[w1,w27,w4,w0,w11,w2],[w94,w1,w4,w0,w11,w2],[w1,w7,w4,w0,w11,w2],[w8,w1,w3,w0,w11,w2],[w8,w1,w3,w11,w2],[w1,w3,w4,w32,w11,w2],[w14,w1,w3,w4,w11,w2],[w1,w262,w7,w3,w0,w2],[w8,w69,w1,w7,w3,w2],[w1,w17,w7,w3,w0,w2],[w102,w8,w1,w7,w0,w2],[w8,w1,w352,w7,w0,w2],[w67,w1,w7,w3,w0,w2],[w52,w7,w3,w4,w0,w2],[w101,w7,w3,w4,w0,w2],[w1,w7,w3,w154,w0,w2],[w261,w1,w7,w0,w2],[w1,w7,w4,w0,w97,w2],[w1,w7,w4,w97,w2],[w242,w1,w7,w4,w2],[w132,w1,w47,w4,w0,w2],[w132,w1,w4,w0,w11,w2],[w8,w132,w1,w7,w0,w2],[w45,w1,w47,w4,w0,w2],[w1,w47,w4,w0,w11,w2],[w18,w1,w47,w4,w0,w2],[w1,w7,w453,w4,w0,w2],[w196,w1,w7,w4,w0,w2],[w1,w7,w47,w0,w26,w2],[w8,w1,w7,w47,w0,w2],[w45,w1,w7,w454,w0,w2],[w45,w1,w7,w71,w0,w2],[w1,w7,w71,w4,w0,w2],[w1,w7,w71,w0,w2],[w1,w7,w4,w0,w246,w2],[w45,w1,w7,w257,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_29 : LevelN true s10_T 5 s10_d_5_29 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 276 [17418690922286330635,6674234523527386221,5106854089436982771,4464021465574334212,3876249551138709421,7921924575750493943,9769678891845022180,16086282197087084341,7923832159694385845,316167140707024849,17390332519436881471,6259729395858927744,3834091562780814162,17745710807178761951,4464627525080794477,16092301410735879030,7924282243887871574,4818716833539132385,7662557606452751862,5616658198519555062,16108062422949289822,6259875343540729430,13308899115298404532,7948274272805613040,18182965776319272671,6259903898710218093,7922306745228798747,6259998387978166229,16076719499409060670,12900119117500976982,891135434830527985,7922314650505310643,16590682360680499990,7412770077347673311,7924280107278429682,7412714931426156517,17685069861308755443,6771924235082805067,12631284610148720444,6771098018422091263,7924019631143192684,16090108428921790294,17998037254319155046,6769101825796695661,6771556624290935004,16090039787163344876,6770236112118871540,16102539576155234061,7922348376873368678,7921984290624046054,896918]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_30 : List (List Nat) := [[w45,w104,w1,w4,w0,w2],[w45,w1,w122,w4,w0,w2],[w45,w147,w1,w4,w0,w2],[w45,w1,w4,w0,w11,w2],[w18,w45,w1,w4,w0,w2],[w45,w1,w7,w0,w26,w2],[w8,w45,w1,w7,w0,w2],[w1,w7,w4,w0,w291,w2],[w104,w1,w4,w0,w11,w2],[w8,w104,w1,w7,w0,w2],[w1,w7,w326,w4,w0,w2],[w455,w1,w7,w4,w0,w2],[w1,w7,w4,w0,w465,w2],[w1,w122,w4,w0,w11,w2],[w8,w1,w122,w7,w0,w2],[w41,w1,w122,w7,w0,w2],[w306,w1,w7,w4,w0,w2],[w147,w1,w4,w0,w11,w2],[w8,w147,w1,w7,w0,w2],[w147,w1,w7,w51,w0,w2],[w1,w7,w457,w4,w0,w2],[w458,w1,w7,w4,w0,w2],[w345,w1,w7,w0,w2],[w143,w1,w7,w4,w0,w2],[w128,w1,w7,w4,w0,w2],[w1,w7,w72,w4,w11,w2],[w1,w7,w0,w11,w26,w2],[w8,w1,w7,w4,w11,w2],[w8,w1,w7,w0,w11,w2],[w8,w1,w7,w11,w2],[w1,w7,w354,w4,w0,w2],[w1,w7,w4,w32,w11,w2],[w14,w1,w7,w4,w11,w2],[w143,w1,w4,w0,w11,w2],[w1,w4,w0,w11,w176,w2],[w197,w1,w4,w0,w11,w2],[w128,w1,w4,w0,w11,w2],[w1,w72,w4,w11,w2],[w1,w0,w11,w26,w2],[w8,w1,w4,w0,w11,w2],[w8,w1,w4,w11,w2],[w8,w1,w0,w11,w2],[w8,w1,w11,w2],[w1,w354,w4,w0,w11,w2],[w306,w1,w4,w0,w11,w2],[w1,w51,w4,w0,w11,w2],[w41,w1,w4,w0,w11,w2],[w1,w4,w32,w11,w2],[w14,w1,w4,w0,w11,w2],[w14,w1,w4,w11,w2],[w1,w175,w7,w4,w0,w2],[w224,w1,w7,w4,w0,w2],[w18,w8,w1,w7,w0,w2],[w1,w459,w7,w4,w0,w2],[w460,w1,w7,w4,w0,w2],[w1,w262,w7,w4,w0,w2],[w1,w262,w7,w0,w2],[w8,w69,w1,w7,w4,w2],[w8,w69,w1,w7,w2],[w14,w69,w1,w7,w4,w2],[w1,w7,w4,w124,w0,w2],[w304,w1,w7,w4,w0,w2],[w1,w7,w4,w209,w0,w2],[w1,w4,w209,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_30 : LevelN true s10_T 5 s10_d_5_30 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 388 [7412796472752760543,18428640938154159610,1995497053611830621,17311095882678757087,1688274634740991853,16073082257132054239,3994129592946128341,8355500531812625907,492545698956605151,18425101220495425664,7923158266118428525,121603131723238231,16093462494038161119,1123049424891611605,12492414538857608927,16100172886067896091,16070165853094230997,17644847419960605046,16085438258380403897,8565568819172587350,7923151671444158646,16101545121515785059,7925621622737599350,16097674810252787943,6772275704494948198,17829173743621721037,5426342704292268883,15266982000993951563,15951172116310609407,9718639724216944351,6773335932614897140,17614667985052950509,16098237805538250301,17645037498066581382,13404647130283204094,13678522270307627441,6773401605760743604,13404647130268375822,10037269623653035508,12937516976762707851,5336199889225805304,16068946812771208075,13652345112413204965,17919988804177391096,17634047442504587629,1179367779772394813,16090063417619178975,10871408203434080518,7596998174783925747,13508229844973470431,11055765987148656120,18200980931571521247,16093734161115719789,6771132212735506054,16564058413650534176,13309466237960482291,5464957557888442168,15667443628479645407,18437982068079001675,10254121026004670269,5474527719816869343,13784140144056510175,13020635360029177138,7923771142034029748,16090037635986677704,6771695162889203952,6799856770766790523,5363206838317681539,7923773340803554808,17329391728232172405,16099105717380745021,6771289443152034021,12877115902732394352,3312299528116963506,16114000375813458852,17491711622528235781,13868955981148316701,14870314940246142732,16564222240997105547,366141028541]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_31 : List (List Nat) := [[w210,w1,w4,w0,w2],[w8,w1,w7,w0,w2],[w177,w1,w7,w4,w0,w2],[w30,w1,w7,w0,w2],[w14,w1,w7,w0,w26,w2],[w1,w17,w7,w4,w0,w2],[w116,w1,w7,w4,w0,w2],[w1,w7,w353,w4,w0,w2],[w110,w1,w7,w4,w0,w2],[w1,w7,w4,w0,w99,w2],[w8,w1,w7,w51,w0,w2],[w41,w8,w1,w7,w0,w2],[w98,w8,w1,w7,w0,w2],[w8,w1,w17,w7,w0,w2],[w1,w17,w7,w0,w2],[w19,w8,w1,w7,w0,w2],[w8,w116,w1,w7,w0,w2],[w467,w8,w1,w7,w0,w2],[w8,w1,w7,w353,w0,w2],[w306,w8,w1,w7,w0,w2],[w8,w1,w468,w7,w0,w2],[w110,w8,w1,w7,w0,w2],[w8,w1,w7,w0,w2,w155],[w139,w8,w1,w7,w0,w2],[w8,w1,w7,w0,w99,w2],[w8,w1,w7,w0,w2,w20],[w8,w14,w1,w7,w0,w2],[w1,w7,w51,w4,w32,w0],[w1,w93,w7,w4,w0,w2],[w121,w1,w7,w4,w0,w2],[w1,w7,w4,w0,w83,w2],[w41,w1,w7,w4,w32,w0],[w1,w7,w4,w0,w117,w2],[w303,w1,w7,w4,w0,w2],[w67,w1,w7,w4,w0,w2],[w67,w1,w7,w0,w2],[w14,w1,w7,w4,w0,w2],[w74,w1,w7,w4,w0,w2],[w57,w1,w7,w4,w0,w2],[w337,w1,w7,w4,w0,w2],[w337,w1,w4,w0,w2],[w1,w52,w7,w4,w0,w2],[w52,w7,w4,w0,w2],[w101,w1,w7,w4,w0,w2],[w101,w7,w4,w0,w2],[w1,w7,w243,w4,w0,w2],[w1,w243,w4,w0,w2],[w1,w7,w154,w0,w2],[w1,w48,w7,w4,w0,w2],[w78,w1,w7,w4,w0,w2],[w1,w7,w226,w4,w0,w2],[w672,w1,w3,w4,w0,w2],[w8,w1,w95,w3,w0,w2],[w35,w305,w1,w3,w0,w2],[w305,w1,w3,w0,w2],[w1,w3,w4,w0,w673,w2],[w8,w114,w1,w3,w0,w2],[w674,w1,w3,w4,w0,w2],[w18,w1,w4,w0,w81,w2],[w8,w1,w3,w0,w81,w2],[w35,w675,w1,w3,w0,w2],[w35,w1,w17,w3,w0,w2],[w35,w67,w1,w3,w0,w2],[w1,w4,w0,w37,w676,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_31 : LevelN true s10_T 5 s10_d_5_31 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 329 [6772744353672806323,14713810501845245697,17633658385712746240,9718577781617172589,7924548499473035272,382235200980720554,18439389583741793503,16111748548602596189,7348334034372527926,16070175695748404703,1576200968268876678,7925955874591208628,17940772963502972872,7922032813518026861,13177296100737343482,4138229670936800753,17561469337539388127,3615823997123382125,18006481095599089375,16140423833866671437,7922665035432589077,16115970669240835931,7924143877264372118,16082967783125302394,8894032155364946933,17840692720595154655,16093452717009116013,5407827955792346198,8565612617630408475,10871597926933294590,12208694226264485369,14330185106385723179,14514521911032638960,186581645820233439,17775781329586678256,823581546570003741,16072950005330997728,2971804130121648755,17493916064952202719,12348290687823816509,5425441643471795935,9495522067250096939,10120678440625758059,18022931478669454832,593906188090595133,18044788177397038584,813827631399591021,9711694857839987624,16117175661264501355,12138525613973538758,13598020401566295371,10336851484619724095,16068987183095985631,3057372897432434416,17356674539733320619,7925001495813944071,17396832831843296805,5812727187302930143,13019909194016714227,9502314514981270004,226765595664244]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_32 : List (List Nat) := [[w471,w1,w4,w0,w37,w2],[w8,w1,w0,w37,w2],[w260,w1,w0,w37,w2],[w1,w4,w32,w37,w2],[w14,w1,w4,w0,w37,w2],[w14,w1,w4,w37,w2],[w18,w1,w4,w0,w37,w2],[w8,w23,w1,w17,w0,w2],[w23,w1,w17,w0,w2],[w8,w23,w116,w1,w0,w2],[w8,w23,w1,w0,w2,w155],[w8,w23,w1,w0,w99,w2],[w8,w23,w1,w0,w2,w20],[w8,w14,w23,w1,w0,w2],[w23,w1,w4,w0,w117,w2],[w67,w23,w1,w0,w2],[w23,w57,w1,w4,w0,w2],[w23,w1,w52,w4,w0,w2],[w23,w52,w4,w0,w2],[w23,w101,w4,w0,w2],[w23,w1,w154,w0,w2],[w23,w1,w48,w4,w0,w2],[w19,w1,w3,w124,w0,w2],[w1,w3,w4,w418,w0,w2],[w1,w3,w4,w470,w0,w2],[w1,w4,w677,w0,w2],[w419,w1,w3,w4,w0,w2],[w1,w272,w4,w0,w2],[w1,w678,w3,w4,w0,w2],[w210,w177,w1,w4,w0,w2],[w19,w30,w1,w3,w0,w2],[w342,w30,w1,w3,w0,w2],[w30,w1,w3,w0,w2,w461],[w343,w30,w1,w3,w0,w2],[w30,w1,w462,w3,w0,w2],[w30,w1,w3,w0,w2,w20],[w14,w30,w1,w3,w0,w2],[w74,w1,w3,w0,w26,w2],[w57,w1,w3,w0,w26,w2],[w1,w27,w0,w26,w2],[w1,w48,w3,w0,w26,w2],[w78,w1,w3,w0,w26,w2],[w18,w14,w1,w0,w26,w2],[w105,w1,w4,w0,w2],[w1,w215,w3,w4,w0,w2],[w1,w17,w3,w51,w0,w2],[w41,w1,w17,w3,w0,w2],[w248,w1,w3,w4,w0,w2],[w1,w87,w3,w4,w0,w2],[w87,w3,w4,w0,w2],[w138,w3,w4,w0,w2],[w198,w3,w4,w0,w2],[w118,w1,w3,w4,w0,w2],[w118,w3,w4,w0,w2],[w1,w251,w4,w0,w2],[w1,w485,w3,w4,w0,w2],[w1,w357,w4,w0,w2],[w1,w3,w4,w0,w486,w2],[w41,w1,w3,w0,w99,w2],[w8,w1,w3,w148,w0,w2],[w8,w265,w1,w3,w0,w2],[w8,w1,w3,w0,w225,w2],[w8,w1,w3,w225,w2],[w8,w1,w93,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_32 : LevelN true s10_T 5 s10_d_5_32 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 353 [16126385273544928752,2688069199380282822,7923151977878326016,6115619111264575484,15483106141980717235,8467857104951963824,17036549850624483511,16122054384362655243,18146399139684808323,15483124808959069549,16081857485202271025,14109151870000690134,5619898457669710323,4323674848550575941,13174963352289392351,6713475916838405304,12731679135183612715,12123121235013186226,12118636303236183263,9273114747362399967,12731877874597590795,5765375543494095538,7228804523131262687,3101588346968370676,17898745218193109845,3950978165466947421,13033316796701531989,16099162460100652540,15483302323806735062,7762700388113707964,18291052743461696991,17664488897576430957,6771196155597377341,17108609658758485663,13311221989723528987,721058423612157953,17361391892762064411,3345597280388098157,16636045861189705499,17647037815727447875,16099926611717611117,17749608469903647718,7236707032993857133,8224818970436151007,17297754330039273183,10745018380462944804,9843072324622411487,5767512291483879577,1969536161179537845,17964416908411214916,17489270029287464557,2606642569315437]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_33 : List (List Nat) := [[w8,w121,w1,w3,w0,w2],[w8,w1,w77,w0,w2],[w8,w1,w3,w0,w83,w2],[w8,w1,w3,w83,w2],[w8,w1,w27,w4,w0,w2],[w8,w1,w3,w0,w2,w319],[w8,w1,w3,w0,w247,w2],[w98,w1,w17,w3,w0,w2],[w102,w1,w17,w3,w0,w2],[w110,w1,w17,w3,w0,w2],[w139,w1,w17,w3,w0,w2],[w8,w105,w1,w3,w0,w2],[w8,w105,w1,w0,w2],[w8,w1,w215,w3,w0,w2],[w301,w8,w1,w3,w0,w2],[w105,w1,w17,w3,w0,w2],[w105,w1,w17,w0,w2],[w286,w1,w17,w0,w2],[w1,w215,w17,w3,w0,w2],[w301,w1,w17,w3,w0,w2],[w1,w17,w3,w0,w2,w20],[w14,w1,w17,w3,w0,w2],[w8,w1,w3,w0,w2,w218],[w8,w1,w3,w0,w172,w2],[w19,w116,w1,w3,w0,w2],[w19,w1,w3,w0,w2,w155],[w19,w1,w3,w0,w99,w2],[w8,w679,w1,w3,w0,w2],[w8,w1,w3,w0,w2,w320],[w8,w248,w1,w3,w0,w2],[w8,w1,w269,w3,w0,w2],[w8,w482,w1,w3,w0,w2],[w8,w1,w3,w0,w2,w483],[w8,w1,w3,w0,w290,w2],[w102,w1,w3,w0,w2,w155],[w8,w1,w87,w3,w0,w2],[w8,w87,w3,w0,w2],[w8,w138,w1,w3,w0,w2],[w8,w138,w3,w0,w2],[w110,w1,w3,w0,w2,w155],[w8,w198,w1,w3,w0,w2],[w8,w198,w3,w0,w2],[w8,w118,w1,w3,w0,w2],[w8,w118,w3,w0,w2],[w8,w1,w251,w3,w0,w2],[w8,w1,w251,w0,w2],[w8,w1,w485,w3,w0,w2],[w8,w680,w1,w3,w0,w2],[w8,w1,w357,w0,w2],[w139,w1,w3,w0,w99,w2],[w8,w1,w3,w0,w486,w2],[w681,w8,w1,w3,w0,w2],[w682,w8,w1,w3,w0,w2],[w8,w74,w1,w3,w0,w2],[w8,w57,w1,w3,w0,w2],[w8,w1,w27,w3,w0,w2],[w8,w1,w27,w0,w2,w20],[w8,w1,w27,w0,w2],[w8,w162,w1,w0,w2,w20],[w8,w14,w1,w3,w2,w20],[w8,w1,w48,w3,w0,w2],[w8,w78,w1,w3,w0,w2],[w18,w8,w14,w1,w0,w2],[w106,w8,w14,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_33 : LevelN true s10_T 5 s10_d_5_33 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 287 [7922588227577181257,7922012536675106964,7924900340489807508,16076564211505507083,17351927303522683878,16636081853813449565,3312745606354464254,16069123218742123266,17623186633286087606,4340378697926196077,3310980115242809753,13796178376512870658,17566740305576589713,17525159373929402221,3314603377630906461,18247560318005141282,7923298352923276228,3809886121709920063,16085854487130333088,17566350680370575350,7922598383907210077,12641037797615681695,11443413279355249375,16076233079499765471,6259722045884025014,16110611022135389692,7923753992421576438,5106847966153274623,18295556041598529019,7922604704964861549,16140740478834761668,11166357831282454791,7925691988649375455,2512760880419017821,10522624905247645589,7925973465689163743,1953365342446197101,4943052473415704799,10695471535122999007,5280765704403410688,16137573881713915033,7921990546543393523,12924752251092918127,495197314323576287,16098315573356180666,10335185620279621622,12732404981073739248,598274239988]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_34 : List (List Nat) := [[w8,w1,w158,w3,w0,w2],[w1,w327,w4,w0,w2],[w683,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w684,w2],[w1,w93,w3,w51,w0,w2],[w1,w3,w51,w0,w83,w2],[w685,w1,w3,w4,w0,w2],[w65,w1,w51,w4,w0,w2],[w1,w93,w77,w4,w0,w2],[w103,w1,w93,w3,w0,w2],[w686,w1,w3,w4,w0,w2],[w121,w1,w77,w4,w0,w2],[w1,w3,w4,w0,w687,w2],[w1,w77,w4,w0,w83,w2],[w1,w77,w4,w487,w0,w2],[w1,w4,w0,w688,w2],[w1,w77,w4,w32,w0,w2],[w14,w1,w77,w4,w0,w2],[w689,w1,w3,w4,w0,w2],[w180,w1,w4,w0,w83,w2],[w110,w1,w3,w0,w83,w2],[w41,w690,w1,w4,w0,w2],[w41,w65,w1,w4,w0,w2],[w1,w3,w0,w117,w691,w2],[w169,w1,w3,w0,w117,w2],[w1,w3,w289,w0,w2],[w1,w170,w3,w0,w2],[w202,w1,w3,w4,w2],[w264,w1,w3,w0,w2,w20],[w74,w1,w27,w4,w0,w2],[w264,w1,w3,w0,w2],[w57,w1,w27,w4,w0,w2],[w162,w57,w1,w4,w0,w2],[w1,w3,w350,w4,w0,w2],[w14,w1,w27,w4,w0,w2],[w1,w27,w350,w4,w0,w2],[w463,w1,w27,w4,w0,w2],[w18,w14,w1,w4,w2,w20],[w106,w14,w1,w4,w2,w20],[w1,w52,w3,w488,w0,w2],[w137,w1,w52,w3,w0,w2],[w692,w52,w3,w4,w0,w2],[w693,w52,w3,w4,w0,w2],[w694,w52,w3,w4,w0,w2],[w52,w3,w488,w0,w2],[w137,w52,w3,w4,w0,w2],[w137,w52,w3,w0,w2],[w195,w1,w3,w0,w2],[w101,w3,w695,w0,w2],[w195,w101,w3,w4,w0,w2],[w195,w101,w3,w0,w2],[w1,w3,w696,w0,w2],[w14,w202,w1,w3,w4,w2],[w61,w18,w14,w1,w4,w2],[w61,w106,w14,w1,w4,w2],[w14,w1,w3,w258,w0,w2],[w153,w48,w3,w4,w0,w2],[w153,w18,w1,w4,w0,w2],[w18,w1,w48,w4,w0,w2],[w106,w1,w48,w4,w0,w2],[w14,w187,w1,w4,w0,w2],[w187,w1,w48,w4,w0,w2],[w187,w1,w4,w0,w2],[w697,w1,w48,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_34 : LevelN true s10_T 5 s10_d_5_34 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 256 [6952980835832109899,6001639820687945731,462186750687863462,4623842237055977028,4625290495571733387,12568971701926638931,12901459118577409819,17716921680509401411,10683923089930009468,10838353982414609913,9258828911182900729,9077158447474608095,16111056610179266464,15307162614818573443,17931150057633203935,13760149616390826045,16140722942415764977,13054806150820442950,4579043578014756675,4391548028798088120,17500861905486722281,13319078536069493694,30947192275878835,12211397309240308663,8072384726539837079,7683678919547346747,17329286250964745718,567173718493431775,7863704924469458110,2656881122836209435,13981107464475959156,6050568605420060151,16076455612464821515,4719195442870595987,3967]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_35 : List (List Nat) := [[w56,w78,w3,w4,w0,w2],[w56,w18,w1,w4,w0,w2],[w106,w56,w1,w4,w0,w2],[w18,w78,w1,w4,w0,w2],[w14,w358,w1,w4,w0,w2],[w14,w206,w1,w3,w0,w2],[w358,w1,w4,w0,w2],[w206,w1,w3,w0,w2],[w18,w14,w1,w4,w11,w2],[w18,w14,w1,w4,w0,w16],[w18,w110,w1,w4,w0,w2],[w18,w1,w226,w4,w0,w2],[w1,w3,w698,w4,w0,w2],[w14,w87,w3,w4,w0,w2],[w14,w138,w3,w4,w0,w2],[w14,w489,w1,w4,w0,w2],[w1,w3,w4,w699,w0,w2],[w489,w1,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_35 : LevelN true s10_T 5 s10_d_5_35 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 65 [17790309210864621535,6083785955504643389,6006945073128267547,8302157686992345055,5343068304794825186,14330423700263824882,16084069366652985208,16071121518720842886,9075999182413493158,4734043188707538817,1051]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5 : List (List Nat) := (((((s10_d_5_0 ++ s10_d_5_1) ++ (s10_d_5_2 ++ s10_d_5_3)) ++ ((s10_d_5_4 ++ s10_d_5_5) ++ (s10_d_5_6 ++ (s10_d_5_7 ++ s10_d_5_8)))) ++ (((s10_d_5_9 ++ s10_d_5_10) ++ (s10_d_5_11 ++ s10_d_5_12)) ++ ((s10_d_5_13 ++ s10_d_5_14) ++ (s10_d_5_15 ++ (s10_d_5_16 ++ s10_d_5_17))))) ++ ((((s10_d_5_18 ++ s10_d_5_19) ++ (s10_d_5_20 ++ s10_d_5_21)) ++ ((s10_d_5_22 ++ s10_d_5_23) ++ (s10_d_5_24 ++ (s10_d_5_25 ++ s10_d_5_26)))) ++ (((s10_d_5_27 ++ s10_d_5_28) ++ (s10_d_5_29 ++ s10_d_5_30)) ++ ((s10_d_5_31 ++ s10_d_5_32) ++ (s10_d_5_33 ++ (s10_d_5_34 ++ s10_d_5_35))))))
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_5_0 s10_l_5_1) (LevelN_append s10_l_5_2 s10_l_5_3)) (LevelN_append (LevelN_append s10_l_5_4 s10_l_5_5) (LevelN_append s10_l_5_6 (LevelN_append s10_l_5_7 s10_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s10_l_5_9 s10_l_5_10) (LevelN_append s10_l_5_11 s10_l_5_12)) (LevelN_append (LevelN_append s10_l_5_13 s10_l_5_14) (LevelN_append s10_l_5_15 (LevelN_append s10_l_5_16 s10_l_5_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_5_18 s10_l_5_19) (LevelN_append s10_l_5_20 s10_l_5_21)) (LevelN_append (LevelN_append s10_l_5_22 s10_l_5_23) (LevelN_append s10_l_5_24 (LevelN_append s10_l_5_25 s10_l_5_26)))) (LevelN_append (LevelN_append (LevelN_append s10_l_5_27 s10_l_5_28) (LevelN_append s10_l_5_29 s10_l_5_30)) (LevelN_append (LevelN_append s10_l_5_31 s10_l_5_32) (LevelN_append s10_l_5_33 (LevelN_append s10_l_5_34 s10_l_5_35))))))
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 2258 = s10_d_5.length := by decide +kernel
def s10_d_6_0 : List (List Nat) := [[w50,w38,w1,w4,w0,w2],[w76,w38,w1,w3,w0,w2],[w76,w1,w3,w0,w2],[w38,w1,w3,w4,w0,w82,w2],[w1,w3,w4,w0,w82,w2],[w134,w1,w3,w4,w0,w2],[w472,w38,w1,w3,w4,w0,w2],[w132,w1,w3,w4,w0,w2],[w38,w1,w3,w4,w0,w2,w119],[w1,w3,w4,w0,w2,w119],[w474,w1,w3,w4,w0,w2],[w90,w38,w1,w3,w4,w0,w2],[w90,w1,w3,w4,w0,w2],[w6,w38,w1,w3,w0,w2],[w38,w1,w3,w4,w0,w15,w2],[w31,w38,w1,w3,w4,w0,w2],[w38,w1,w3,w4,w0,w2,w13],[w5,w38,w1,w3,w4,w0,w2],[w9,w38,w1,w4,w0,w2],[w38,w1,w7,w4,w0,w2],[w8,w38,w1,w3,w0,w2],[w38,w1,w3,w4,w32,w0,w2],[w38,w1,w3,w4,w0,w2,w20],[w61,w38,w1,w3,w4,w0,w2],[w14,w38,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w213,w2],[w109,w1,w3,w4,w0,w2],[w104,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w2,w249],[w359,w1,w3,w4,w0,w2],[w1,w146,w3,w4,w0,w2],[w50,w6,w1,w3,w0,w2],[w50,w1,w3,w4,w0,w15,w2],[w50,w31,w1,w3,w4,w0,w2],[w50,w1,w3,w4,w0,w2,w13],[w50,w5,w1,w3,w4,w0,w2],[w9,w50,w1,w4,w0,w2],[w50,w1,w7,w4,w0,w2],[w8,w50,w1,w3,w0,w2],[w50,w1,w3,w4,w32,w0,w2],[w50,w1,w3,w4,w0,w2,w20],[w61,w50,w1,w3,w4,w0,w2],[w14,w50,w1,w3,w4,w0,w2],[w6,w34,w1,w3,w0,w2],[w6,w1,w3,w0,w2],[w34,w1,w3,w4,w0,w80,w2],[w1,w3,w4,w0,w80,w2],[w98,w1,w3,w4,w0,w2],[w700,w34,w1,w3,w4,w0,w2],[w360,w1,w3,w4,w0,w2],[w34,w1,w3,w4,w0,w2,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_0 : LevelN true s10_T 6 s10_d_6_0 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1112 [3297203749271896805,12695653948170831554,3395471947845338321,897338936469295,68768893357655558,2382159974315963419,39439545480049308,14055660753117110444,14181893711733717469,14542494084986691008,5820111005311765552,5359174758656458995,5702225697438984662,2531624696309612247,17474542875177018978,4895895701599412903,2446010147620795660,1589562200985641507,16315170436897816818,8285136713290053427,6364198150172011298,9490507149441215339,7266551781047811971,3666638119915223140,16077427642921528159,1982488863634956896,5990505878155135295,3843458568575473336,2455375860680705636,13165624989335645291,6587420795502528758,805913479596865055,4261480578462906143,2648714718540384242,797416068849909773,14525498808810467381,5981614500121388233,4111519428460106667,6124952259589779761,17516962075402154227,644942679015169920,3908899305669201088,5420134080919560243,9582920257799845939,10443899839718832703,2275658049206234880,9363503698410779642,4898332068589473071,1723570333923313,17375161193120067676,8430679347588043441,13768977677709025153,11411843632979636757,17452565113862221244,11742924032839070232,2446175014892147687,1007038177102419795,8686740952395834568,16105777390599483571,1948996852975353472,12914337672976188463,3545336619465061178,13164926313848073015,1006363555902483441,6364249689214387049,17402339691229139962,7161835248709507341,10311979892258763078,8441197877841312436,17615379641803428430,17558399371045499224,11592056495903017485,2305955179278623730,8399067411251164080,13544189810512359424,17327871738619822082,6004231887636193227,1004361091202006000,1005768604418891722,17838535435653174234,3842189649515844597,2446174988735436943,13766025452091027763,3619591399065632524,17525814348171129312,11591987415380593165,383909875313937915,846460186171887551,17381920392264834078,415070997658287979,8930980082139119390,3978988205042261567,16069783943975737109,1005278209754760880,7370579934867437435,15128219148538028512,6972978700457291730,12886192647798120550,284322757179699011,8050450583193068466,12817322536107712003,2493602166464042227,7017217009043326529,1007080911664844273,15801390363124651004,17612934115804301556,9821521696038665485,12855230618964992207,8030286618790144045,13622809272574772983,17591998174562696006,8225739038503334372,12838952522772709007,135353240277988903]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1 : List (List Nat) := [[w1,w3,w4,w0,w2,w111],[w475,w1,w3,w4,w0,w2],[w92,w34,w1,w3,w4,w0,w2],[w92,w1,w3,w4,w0,w2],[w34,w1,w3,w4,w0,w15,w2],[w31,w34,w1,w3,w4,w0,w2],[w34,w12,w3,w4,w0,w2],[w34,w1,w3,w4,w0,w2,w13],[w5,w34,w1,w3,w4,w0,w2],[w5,w34,w3,w4,w0,w2],[w9,w34,w1,w4,w0,w2],[w34,w1,w7,w4,w0,w2],[w8,w34,w1,w3,w0,w2],[w34,w1,w3,w4,w32,w0,w2],[w34,w1,w3,w4,w0,w2,w20],[w61,w34,w1,w3,w4,w0,w2],[w14,w34,w1,w3,w4,w0,w2],[w60,w1,w3,w22,w0,w2],[w1,w3,w22,w0,w15,w2],[w21,w1,w3,w22,w0,w2],[w31,w1,w3,w22,w0,w2],[w12,w1,w3,w22,w0,w2],[w1,w3,w22,w0,w2,w13],[w24,w1,w3,w22,w0,w2],[w5,w1,w3,w22,w0,w2],[w9,w1,w22,w0,w2],[w1,w7,w22,w0,w2],[w36,w1,w3,w0,w2],[w1,w3,w22,w32,w0,w2],[w1,w3,w22,w0,w2,w20],[w61,w1,w3,w22,w0,w2],[w14,w1,w3,w22,w0,w2],[w6,w1,w3,w4,w0,w10,w2],[w1,w3,w4,w0,w10,w2],[w19,w1,w3,w4,w0,w2],[w6,w1,w68,w3,w4,w0,w2],[w103,w1,w3,w4,w0,w2],[w6,w1,w3,w4,w0,w2,w44],[w1,w3,w4,w0,w2,w44],[w130,w1,w3,w4,w0,w2],[w6,w1,w46,w3,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_1 : LevelN true s10_T 6 s10_d_6_1 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1125 [9707093959117033978,16203816353265480991,11926997797518719107,1197823662255104223,1005188189878603544,2389969801082520206,9559044007032005160,13289243849419380662,16000710335748461414,16094496165426499791,12749936827334770400,17356666389078193589,17355543174352670194,13485508079852605197,7359488871262715151,8570595690235263778,14950678795285225403,17452006625331056114,17848643980811218701,16094607317093375798,13686685347964369904,18442486691906696629,18045642279958544413,13897844906831839292,1005112919147509503,1008576518850404286,11470670033524416351,16090032093621603570,1012746482140770512,16203896543697047032,17356808023981362687,16127124162071178486,5714786496974487024,16592506722683470145,4912598146917408257,1004849033621069633,12751082110445477759,15344999364928696083,17356728869917232632,17444023623999057711,18072703087437349516,1004477912657097228,17807233056008953663,11684909267861774621,3156831052868358623,7636266115570739497,14959148796725164439,13479801028788088061,16073025591731821313,15811494922258611473,18059471747994014015,12836664880249578198,10530237414870297133,17663644919664877042,41022475936380677,11053638437551676304,10644857913498280287,16844058520761373330,2513604466863540721,2158053382054637570,15923901153951257091,3593632772527368738,14770160753870617458,2281820579229802975,11903541190404021749,11574280755762667962,11141465289712640863,11753822319321949279,2966801089102471074,8622742009496414762,12682623236230852463,3014871464411555761,2440930053349685490,296663319886572068,8888798379216330587,17415841241223379615,18203298378157071289,12978804861974582301,5917161539618473200,4746784060940953081,2159808126480489984,18393227664042097108,18433068280553937881,5989218108206259973,6853139429827288570,16155852209099893238,16116969038038769140,15515427476740896337,16097661535016317074,16109904295484168529,2440836235990531345,765388681555156478,16160355754723893022,5979026712872214417,10589403026529604063,27548889566419865,2159923069753204633,12488369243325109782,10063898227379426810,243721740569362911,2160410467336495131,2997740016985860805,7052401242878123513,10908245081941119414,10644989528023590505,17483793245860899374,8049654345192412701,7052590965600951805,7044104856978190782,18333903767929004486,2161237300390665239,18057919730368167269,7225170310896632984,8205284737283624802,17469990038880591344,8205310701119183658,13146534336244686324,5671579252771470153,2157908901154615775,8205536217807107751,18334681673015512764,6141010493441636125,12977155262307320899,3110654192714075581,13032083330796352180,2157387081263143757,4198559375738430056,13493145681209344853,13439268607480738939,9358387341430572978,7089866533897202619,2774935909354182394,4072291198864520838,10511302046860713464,9333189707624368192,6148600638643707377,16084920478280326964,3118888600135287953,4938272481997872939,4919727846562969275]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_2 : List (List Nat) := [[w1,w46,w3,w4,w0,w2],[w6,w60,w1,w3,w4,w0,w2],[w6,w1,w3,w4,w0,w15,w2],[w21,w6,w1,w3,w4,w0,w2],[w6,w31,w1,w3,w4,w0,w2],[w6,w12,w1,w3,w4,w0,w2],[w6,w12,w3,w4,w0,w2],[w6,w1,w3,w4,w0,w2,w13],[w24,w6,w1,w3,w4,w0,w2],[w6,w5,w1,w3,w4,w0,w2],[w6,w5,w3,w4,w0,w2],[w9,w6,w1,w4,w0,w2],[w6,w1,w7,w4,w0,w2],[w6,w1,w3,w72,w0,w2],[w8,w6,w1,w3,w0,w2],[w6,w1,w3,w51,w0,w2],[w41,w6,w1,w3,w0,w2],[w6,w1,w3,w4,w32,w0,w2],[w6,w1,w3,w4,w0,w2,w20],[w61,w6,w1,w3,w4,w0,w2],[w14,w6,w1,w3,w4,w0,w2],[w125,w6,w1,w3,w0,w2],[w6,w149,w1,w3,w0,w2],[w171,w6,w1,w3,w0,w2],[w6,w1,w3,w0,w10,w2],[w1,w3,w0,w10,w2],[w19,w6,w1,w3,w0,w2],[w19,w1,w3,w0,w2],[w6,w1,w68,w3,w0,w2],[w103,w6,w1,w3,w0,w2],[w6,w1,w3,w0,w2,w44],[w130,w6,w1,w3,w0,w2],[w6,w1,w46,w3,w0,w2],[w6,w60,w1,w3,w0,w2],[w6,w1,w3,w0,w15,w2],[w21,w6,w1,w3,w0,w2],[w6,w31,w1,w3,w0,w2],[w6,w12,w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_2 : LevelN true s10_T 6 s10_d_6_2 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1124 [6879562867775595106,5301263868711097655,4686028374305349199,2290394851815932404,10511203295414844340,2158462475914120894,7233080557802139402,5052674182830384347,10693312976042532342,2497908941898671658,7090560446177112543,13507455797058380255,2263654703527051767,18138425481529794036,16108173696626825757,18132019296933922705,12613381572918299165,18267127185869661734,6554909762612782197,8877147397980856799,17909551138888086191,16097689603475990813,6591998113502392497,16080979835541905243,16103547484641801137,12817098764514211249,808873181759535031,842699799258853555,17505506809204121072,8205355240256560912,10961182151355099125,17508748364791804847,266189425839305440,13969901825752478175,3657449684256096256,5467640916565757007,887148782176338399,11664246197767495470,4331886361879191038,12817064348249874176,17328758384658083852,4919725866582314013,16079051010577024623,17843788682451962561,12685727415039707933,5603004904784010739,4693898782730797535,2162366203597807426,7362573900118357094,17587758857758970336,17915846916259973405,558974029683251997,13194968859669709926,15122880642404337732,16171051845003723812,2158359750196796914,4912951398165099613,17457215623243358018,17626277434349358365,8205277176614137117,16116727195704958540,1196864520855685041,17334872964328051167,15933159906163871005,18239014243272433146,2170156008939250143,2157292519860330305,2158879945517327438,2158462549888988168,4630510323717226983,17617551727123685855,16089639492773776925,2160568794335890145,3318838327039094990,1089293590835691524,17428696615417700395,194765149717394097,428368970474954975,4815544816273650143,3116491236529848799,17626840401355272671,13771431807198474013,3161278395950363103,2159961704310500331,18383129568782562558,16073397578948873787,3311274783633437186,8083387398398042704,18015207269774918367,17352419924661743661,5693359032886107933,2390832040556703220,17659422559909909215,3311190953109986161,16085592528502579041,3312418276775278866,3313544177797428897,2512992296934498257,17447753763504649136,16091974945128526381,2512898031795942946,17994733604737776056,17230204976099996205,16128003740487769901,17308142549184265762,16083249212528988973,331858730704716850,16088321178291094192,16088031334376359474,3665723066356203249,3665810447349768007,17490910989165392570,4806490883830567725,5710563356825476907,3135050985631593183,17561891286229434155,16088034291696477229,12949892780753024322,11830385861785300466,13524076219376787243,17563830598318173682,13039033285279810861,17559907541476064067,1042007701005613,4270632002515033915,4268133912086467295,5971655655511577311,4921399611542023674,4805345531665830367,17849076990096528095,3311357743864217645,7124419929938833397,17361903977410241201,5643818779937804333,3310817388822422239,7124507890897051446,7858559445754064374,3312787712576249698,7124631036316802982,17428666000284724733,12903621326873485059,16099557171965406707,2823179396339484625,4270616609337564996,16081028539356639967,8587791037695410690,8277500863731757791,17465767594701861562,4783631255405015085,2797011839385760479,16124907548810636214,9799677620163313010,16075649394560655104,9430300322573825298,7506926096337087987,530219000210674,9430293782198411122,3313104370754137592,8971978745396228792,207125843632381755,16074463155444592116,2750876887926849874,9430511428749734459,2967293342616464895,2635414168642011888,8731906363214081522,3539259291387597535,12190665865128051234,6881832226958945778,3312337250128962088,4271166599413817305,1359870828043933229,12682201675330544569,17560133780985425395,1005642621596146221,3311169230701048458,7651041421851048778,16081152717328196319,17469465300229290770,2821271585350126125,11736138336386843359,16103643974109884969,33725217954]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_3 : List (List Nat) := [[w6,w12,w3,w0,w2],[w6,w1,w3,w0,w2,w13],[w24,w6,w1,w3,w0,w2],[w6,w5,w1,w3,w0,w2],[w6,w5,w3,w0,w2],[w6,w1,w73,w3,w0,w2],[w6,w1,w0,w25,w2],[w9,w6,w1,w3,w0,w2],[w9,w6,w1,w0,w2],[w6,w1,w7,w3,w0,w2],[w6,w1,w7,w0,w2],[w35,w6,w1,w3,w0,w2],[w23,w6,w1,w0,w2],[w6,w1,w3,w32,w0,w2],[w6,w1,w3,w0,w2,w20],[w61,w6,w1,w3,w0,w2],[w14,w6,w1,w3,w0,w2],[w21,w1,w3,w4,w0,w2],[w151,w1,w3,w4,w0,w2],[w151,w1,w4,w0,w2],[w133,w1,w3,w4,w0,w2],[w133,w1,w3,w0,w2],[w1,w3,w4,w0,w2,w100],[w1,w3,w4,w0,w100],[w53,w1,w3,w4,w0,w2],[w53,w1,w3,w4,w0],[w60,w1,w3,w4,w15,w2],[w60,w1,w3,w4,w0,w2,w13],[w5,w60,w1,w3,w4,w0,w2],[w60,w1,w7,w3,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_3 : LevelN true s10_T 6 s10_d_6_3 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1074 [17344171380563682015,13771432555242307101,17956660685072368351,16137855358547735597,2822475895580521314,3310905347483557671,8336971287459192746,8553144225036022495,11181865626974532319,14640634709326638583,1359993539554816735,14352396292989398525,18099389221481636964,877625164688128911,17564846877540729567,16099293301502331949,10306983487599409090,3313456214075170564,15865605027769826252,17451204326707819042,17508919990726697680,3310887274294676781,8201863209142116321,13134263691362095839,3311908105569040311,17469457654537707350,6714290577436770484,17705251926665892575,10583450525737607032,11736286268265999868,15194895750958624251,11325982222483009014,18217869446280303327,15194998902649511213,13610405185459511151,3313789367513642421,4818749544007393136,16097604459902086647,3314212680162473826,2174664355795361783,17645911748142883551,1133268810734722605,3312365499893820925,16117870649814474638,17707558760755362786,1093800489014783533,17578357689307755231,31294256779841325,4271931287150734836,16085591428934791903,4263487037450203426,355849714965656287,14928856328362212096,17488006077209393920,9524535633861644333,16081112018545926203,8349739063831392898,7867215755768804063,17500771549496992479,16140969169778504638,16079010783077588801,278941717795893763,6934968398199668211,16100120109735075584,3311309968039082498,16126246828421341076,4463876727070651826,16109443970257252464,4466449189714131459,1432127355572445136,16078200250319175680,4464496455200928531,207077819290746977,12911246336377105916,7124577160118551263,4048165911849741808,16085689285433548603,3310641465925696674,16085624414352367405,4464193685721167635,2157240584791127185,4463828290223923071,13406635587729158817,17929638447358128863,12732025773605498413,17294863823253093875,4463067712799694637,18308222999971750065,16131645307495641405,12320778616658853378,18114285937591210719,16073978140415731501,3311311067551756835,11736355537520091096,4336395463371140597,18001696114410308319,16131381479449013549,4465076997894042915,17293983363854753666,16123517764787741245,2611839286258912547,17380480591970903007,4463968689098841928,4464250164496232625,18135910134845553488,16122092774615915309,16104940372742766306,8011346507494984467,13992120005109153796,16081146103600439083,5273142696820784226,14042130377077304823,3737722905930424182,10609909198830648822,5418920223891649689,4251730048072277819,3257192299951366879,12698777856658038587,12750603087093423875,16408359327963673523,11795965654567966448,1359892761131757050,14042165561346219843,4552561923293261307,7578981220766465522,7223199049229549042,18096553405169201887,16106066299588670269,739679976451672387,8049126550861504315,4464109822152031733,4890702159601196996,4252873589685959470,12682201675620807227,17357914561623440883,3314001572655765972,9456992023547165519,17677718446917226043,9884827597234524461,2395337774790426098,4465692722766102000,3310640247372337076,5971495127005454097,14712695601901153776,17794530677580813023,16128021351261798189,6043614870274029875,8017082858358513940,1302149781978095910,2384591397544832801,4049111086084985429,8295093089583965991,1518121487753679219,16518630827437716245,16138963665433784754,4463899827081451394,7196500511903965446,1239988696730440114,3131200838253680225,5278747813964804372,1590099728495044905,16078380026354242582,7196538991152145507,4465185156263984630,16080147012089143702,10044116859871570531,9499848601368290271,10991616911604605919,2159800545427154020,2168908590014657089,8750547813105791618,8683067487316472801,2441400192525759455,6724964076379645624,17573404617181721567,8349428631916728605,16097903498715455268,17840796582186710899,14356896287337457469,5133525361368710649,17815675474566018015,9502340393082281847,2821260942765848978,4475314550269459705,17501316774832644319,17370983089011902525,13295716232456529981,4465396262555172346,18051517802883571527,17779278703519840317,11979000393175336509,2126789499906520031,7196474394026083295,130240046579190]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_4 : List (List Nat) := [[w60,w1,w7,w4,w0,w2],[w35,w60,w1,w3,w4,w0,w2],[w23,w60,w1,w4,w0,w2],[w60,w1,w3,w51,w4,w0,w2],[w41,w60,w1,w3,w4,w0,w2],[w21,w1,w3,w4,w0,w15,w2],[w21,w1,w3,w4,w15,w2],[w12,w1,w3,w4,w0,w15,w2],[w12,w3,w4,w0,w15,w2],[w1,w3,w4,w0,w15,w2,w13],[w24,w1,w3,w4,w0,w15,w2],[w5,w1,w3,w4,w0,w15,w2],[w5,w3,w4,w0,w15,w2],[w1,w4,w0,w15,w25,w2],[w9,w1,w3,w4,w0,w15,w2],[w9,w1,w4,w0,w15,w2],[w1,w216,w3,w4,w0,w15,w2],[w1,w216,w3,w4,w0,w2],[w109,w1,w3,w4,w0,w15,w2],[w1,w7,w3,w4,w0,w15,w2],[w1,w7,w4,w0,w15,w2],[w35,w1,w3,w4,w0,w15,w2],[w23,w1,w4,w0,w15,w2],[w1,w3,w0,w15,w26,w2],[w8,w1,w3,w4,w0,w15,w2],[w8,w1,w3,w0,w15,w2],[w1,w3,w163,w4,w0,w15,w2],[w1,w3,w163,w4,w0,w2],[w1,w3,w0,w15,w107,w2],[w19,w1,w3,w4,w0,w15,w2],[w19,w1,w3,w0,w15,w2],[w1,w3,w51,w4,w0,w15,w2],[w41,w1,w3,w4,w0,w15,w2],[w1,w3,w4,w0,w15,w2,w20],[w14,w1,w3,w4,w0,w15,w2],[w1,w3,w4,w0,w49,w15,w2],[w1,w3,w4,w0,w49,w2],[w1,w3,w4,w0,w15,w2,w152],[w1,w3,w4,w0,w2,w152],[w79,w1,w3,w4,w0,w15,w2],[w79,w1,w3,w4,w0,w2],[w56,w1,w3,w4,w0,w15,w2],[w56,w1,w3,w4,w0,w2],[w1,w478,w3,w4,w0,w2],[w21,w1,w3,w164,w0,w2],[w21,w1,w3,w28,w4,w0,w2],[w21,w1,w3,w28,w0,w2],[w1,w3,w28,w4,w0,w2],[w1,w3,w28,w0,w2],[w1,w3,w4,w0,w15,w2],[w153,w1,w3,w4,w0,w2],[w21,w1,w3,w4,w0,w2,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_4 : LevelN true s10_T 6 s10_d_6_4 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1144 [18411805215848390475,5464341838033520957,7196530369287422027,16090108454290711735,15577377851173631859,16116199371383931871,16074671670022159747,9827944017251348883,6292254217379345375,2194580641590326247,8578083385110130688,4466009384133475832,16069037772374505399,18191129217026625891,16100726644231260477,7089755435833357971,1771005210671701892,4466044569049233169,2472777603755273145,16104190431910031889,17339949126178963091,4463885464906963517,16085237129820486442,17772294133213369507,16107755151059528253,4466343636497201571,11808414299958009802,9377412374849256671,3115912272061021688,16085518600524134924,894877098429220019,12961231350961517535,12961170809051364857,18411524435403964699,16117043803816184125,18281200933787909299,1208055395234474813,16080733525074239361,4464127018941675187,14114118770574483276,12411350767767404023,17546551691518395359,10655458406709582909,954199912812920316,1227562924531072504,4465499208912998679,15266968582956454188,15266934555010149874,4464426085569072147,15267058966896828253,3832780114864681160,5985495770030333701,1287938500147273555,1232178559336394235,15266940212244751327,15942169281497915147,15267089753125307103,2179162656223346174,4463545571212517339,2967293480811173182,888585574546825699,3513286401673364306,16093344361545314499,4463543059652409315,16082827325439467422,55509106049367011,4464073146373980895,4463318733604997992,14114223224110964650,17167156509754015221,3527408799604270047,17348080117308584927,17320630814163025725,12319583448572391229,10321684732559310320,17572956951744339848,4464157112830737915,17348089717241143279,16072234711221337917,824360256740646131,16113189239644217102,1174861918175932420,5616557043106071263,16106285000399576880,1915119532554188292,5619850241103354641,1950511903673671568,10655263641502155184,3304256700601522970,7104903736118084831,16122972399512902500,5105784681376513284,1232741509294641471,16419862197888197599,21942901462503174,17315775439196208625,15807985510601725151,4467188059874615652,4466396410926027708,5207900279567297375,16111491187045700831,5619850241099013779,16113259608455503760,4466934969486392531,15068479839321955695,16081750723323355099,18004225008871318292,17659986174196188957,16096232292302700621,4464997816127583762,4463317642683300744,15266971006082998027,17490261175512743421,10655382513597251389,10470297477238050303,12776136455270044895,5616214224868036090,5044680247024153825,2471911887718130911,14133666984720803039,5618331030093225888,9389432535880902754,10542358108914176991,2656848000060474335,15266946223617232378,5619406978924170736,5619688452490846001,1302201296100646882,17641690298070643679,15409334265549417789,11551156921036721653,16088813135486387423,16118750260616884276,5930662461238612260,2657033492654335199,16105239478794407411,10583365497561936819,16095088779513952390,9598652182966079443,6002724660188602277,7155640119173519496,15267065632692428763,5618400299242769905,4059247613081387667,3809843414452286687,10583362922038484763,16099592382227282055,6939476173319078115,16119031746174995962,16087225074632750884,5618580146300516884,17610837426257059779,16132542573693625165,9024642538024663092,17799597502307099615,8225003457570910285,8590674800964678183,8071050884084250419,4962731690140565170,17833887583305281057,7466945591807784013,16079798072965476018,2757574223019845779,9533548065109195566,7027295553523893471,4962865969101714017,4962732879928177979,5066186888718863868,16955688569819946824,17466128046265675444,5620286585148967229,13205210374515585541,17605942263332420418,8598743214749865293,8205357674967618783,5356151385951106041,16085667432676152543,16073648409352715604,16092297228055344819,1437894810581126387,2498803465790297645,16523131053651670354,8206303156500581874,1607212248491578591,4463671158417548511,7268588032178983589,116]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_5 : List (List Nat) := [[w1,w3,w4,w0,w2,w75],[w259,w1,w3,w4,w0,w2],[w21,w1,w3,w4,w0,w58,w2],[w1,w3,w4,w0,w58,w2],[w21,w31,w1,w3,w4,w2],[w21,w12,w3,w4,w0,w2],[w21,w1,w3,w4,w0,w2,w13],[w21,w5,w1,w3,w4,w0,w2],[w21,w5,w3,w4,w0,w2],[w21,w1,w4,w0,w25,w2],[w21,w9,w1,w3,w4,w0,w2],[w21,w9,w1,w4,w0,w2],[w21,w1,w7,w3,w4,w0,w2],[w21,w1,w7,w4,w0,w2],[w35,w21,w1,w3,w4,w0,w2],[w21,w23,w1,w4,w0,w2],[w21,w1,w3,w0,w26,w2],[w21,w8,w1,w3,w4,w0,w2],[w21,w8,w1,w3,w0,w2],[w21,w1,w3,w51,w4,w0,w2],[w41,w21,w1,w3,w4,w0,w2],[w21,w1,w3,w4,w0,w2,w20],[w21,w14,w1,w3,w4,w0,w2],[w64,w1,w3,w4,w0,w2],[w64,w1,w4,w0,w2],[w66,w1,w3,w4,w0,w2],[w66,w1,w3,w0,w2],[w1,w3,w4,w0,w2,w298],[w1,w112,w3,w4,w0,w2],[w31,w12,w1,w3,w4,w0,w2],[w31,w1,w3,w4,w0,w2,w13],[w24,w31,w1,w3,w4,w0,w2],[w31,w5,w1,w3,w4,w0,w2],[w31,w1,w7,w3,w4,w0,w2],[w31,w1,w7,w4,w0,w2],[w35,w31,w1,w3,w4,w0,w2],[w23,w31,w1,w4,w0,w2],[w31,w1,w3,w51,w4,w0,w2],[w41,w31,w1,w3,w4,w0,w2],[w24,w12,w3,w4,w0,w2],[w24,w1,w3,w4,w0,w2],[w479,w1,w3,w4,w0,w2],[w12,w1,w3,w204,w0,w2],[w40,w12,w1,w3,w4,w0,w2],[w40,w12,w1,w3,w0,w2],[w40,w1,w3,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_5 : LevelN true s10_T 6 s10_d_6_5 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1097 [12790646814246776314,7268640808614813574,10830585600586080135,9675502646561441077,4478043537276626143,2766937256172397909,16321768863028366836,17748117172423358338,12615189917487678687,10583232753513586476,2832190422987249691,16088913901837570899,5618087563027674484,3809788300914646919,2501553856125578527,2166814304022814482,2459283299226672930,7727599666731828447,16103938924410430082,16138453516838370676,14428955001841754244,16101077711523282095,2440706997955836291,5616600698910748148,17388213778138849080,16119594690673583181,2893461467158147668,17835626063371313432,16116217000616757325,5619794006701374340,8579648995721535464,6156828973950791680,1663928533541773175,5617977848584173425,6115610483460744985,8570652822624215220,5618316259713303775,5616438701695754180,8421703050726793205,10727338252159725746,10655267760031014387,1853095868611031321,9016586120264455391,7268639709016183602,5425562688173854199,5618362845872344563,18249957418067820612,16127176949953951053,17908086696743661668,6870045468905113421,5619810497288809968,16075684625176808391,5618949580965933956,2981359826842738585,4463869109477348575,16097921122842833093,3130001871842270084,8596800522633696479,8610764701968496503,14433464008188908511,17415421619041787803,1359918238320929085,5618980939724226232,16135248551071314311,18407582949760217508,12630712330021361741,5071680236818209214,17755012673779091044,4962685606192927877,7268570439809056240,11880383069279374842,16073887584729320948,2199127744824023955,2407822646736557553,5616630458728342570,7037523102328124042,2894254214019866532,13424653212535698655,7660050989490476255,15370206956699733490,3288999606267634911,4201278549601195231,3554769910021566645,10583207545280858936,806341275026660159,1232633568072610577,17344219690891941141,9375915758692858445,5616517644144836379,13033183460401143563,6579180389089099283,1230420814850023707,3110655392779616614,5278747814855045396,3117252434810239305,12878412109000873489,16103550593863912946,4475088052222294196,13033183998820201695,11736277145638269629,1383976349201653633,1550703973662996609,15191571671406757441,5616290701053664762,5616899465744277276,1469936362014504426,17429331114992131934,12733047747400145725,11736235828290735611,17909494079764167347,2440901854775811149,12415844779366829563,5618729053058081759,16112557828711774156,11808347045991750689,18065309725658838711,17427890363097414477,2289199833856035373,958699049954006323,18083276106478432433,13737350180849767647,5617876456320271540,9941068216829627339,5460418786609177311,12958228233865184479,5407428195602222580,17308823289410220363,13073190989478615885,804750201064393552,826387776662450176,13216426581507235720,4729143881827748720,5616425576317640518,13033147756024894621,18146374689257301093,15339110943944789325,2690089538912495757,17408369855406716403,5618102969524458061,2460462992819128573,16655003371638441571,9607416087540530,2964183151969024807,2568142301200261755,5617084808698733218,12878929745873188686,16078522176207974955,16492021641691210913,16080354116612071975,2470855493357087204,5619618083395855583,16073948868863469534,4912216336521842404,1102818842237420215,52719060253389867]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_6 : List (List Nat) := [[w40,w1,w3,w0,w2],[w12,w1,w3,w4,w0,w54,w2],[w1,w3,w4,w0,w54,w2],[w217,w12,w1,w3,w4,w0,w2],[w5,w12,w1,w3,w4,w0,w2],[w5,w12,w1,w3,w4,w0],[w5,w1,w3,w4,w0,w2],[w12,w1,w3,w4,w0,w2,w13],[w12,w1,w3,w4,w0,w13],[w12,w3,w4,w0,w2,w13],[w12,w1,w73,w3,w4,w0,w2],[w12,w1,w4,w0,w25,w2],[w9,w12,w1,w3,w4,w0,w2],[w9,w12,w1,w4,w0,w2],[w12,w1,w7,w3,w4,w0,w2],[w12,w1,w7,w4,w0,w2],[w35,w12,w1,w3,w4,w0,w2],[w23,w12,w1,w4,w0,w2],[w12,w1,w3,w72,w4,w0,w2],[w12,w1,w3,w0,w26,w2],[w8,w12,w1,w3,w4,w0,w2],[w8,w12,w1,w3,w0,w2],[w12,w1,w3,w51,w4,w0,w2],[w41,w12,w1,w3,w4,w0,w2],[w12,w1,w3,w4,w32,w0,w2],[w12,w1,w3,w4,w0,w2,w20],[w61,w12,w1,w3,w4,w0,w2],[w14,w12,w1,w3,w4,w0,w2],[w24,w1,w3,w4,w0,w13],[w5,w1,w3,w4,w0,w2,w13],[w5,w3,w4,w0,w2,w13],[w1,w73,w3,w4,w0,w2,w13],[w1,w4,w0,w25,w2,w13],[w9,w1,w3,w4,w0,w2,w13],[w9,w1,w4,w0,w2,w13],[w1,w7,w3,w4,w0,w2,w13],[w1,w7,w3,w4,w0,w13],[w1,w7,w4,w0,w2,w13],[w1,w7,w4,w0,w13],[w35,w1,w3,w4,w0,w13],[w23,w1,w4,w0,w2,w13],[w1,w39,w3,w4,w0,w2,w13],[w1,w39,w3,w4,w0,w2],[w1,w39,w4,w0,w2,w13],[w1,w39,w4,w0,w2],[w205,w1,w4,w0,w2,w13],[w1,w3,w72,w4,w0,w2,w13],[w1,w3,w0,w26,w2,w13],[w8,w1,w3,w4,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_6 : LevelN true s10_T 6 s10_d_6_6 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1165 [5617162220294400946,5617102399999368991,2821269398064182351,17644865591571424223,5618081440880451365,5618134217406078847,16104015608264581039,6773401607218265588,16491951272745099008,17445588099053589032,2159446195921120061,6769228145508933379,6770042597093531440,423148507923603280,11555666022522445303,16122989970335326052,16167356438990185460,16096513757820761311,1576185035645986483,8226719662162108304,1128765212214655880,3391019665862287151,6553267561443763998,1576103920357057247,6140804420906081779,2457521964857976387,11808217185620294523,13120638742257912567,13165912964746796534,18064322906528243191,3000206231976501069,2873681356189990671,1576015985732888354,6771145487518162431,6769796306491006738,2729057196989872706,2729025647097012101,6771314400998071944,5616009292620571298,6769951336456118127,8070484059398061010,16086961184807640875,8605102721874752773,8613765358481785335,18385346528227567071,2525154911486202461,17308832154233419231,806341651392859981,3881895474608070519,15946673666341953013,1096075268052191,1870366028588704991,3557265316569810399,3310813537931498975,11808274593127456714,9393929542736236025,17885446898295100639,5616047366824170333,8625201608753376175,22040808198067080,13784938968969530864,16089961025637834571,6771186089175413269,3593713133521592243,10028943120329747954,10166277918397473759,3701392876587015672,16099228877988421495,11181864741253349445,6771005109685876085,17644869625105057796,8608268997651455869,9762576798300632095,17529662471897620344,16088566872390321245,17817893205671093829,6769221402192675933,17755084993079861136,4710195963312706653,13527677820060557179,2729115807144166879,9465990406880492195,16985402819815028191,17356668887661431072,18250238894883347959,10661391951459574877,17390050750305879519,5619291338670285869,16491901150474592237,6769233831263592209,9574611292519784273,17099597301250416112,17957505321261143519,11845705217278473053,2692580292028931570,16077556960968433478,13487702336276080692,5034819178304067039,9223176299447450547,6769627889771306489,17809860619916932981,423227683124258141,1932365597645680112,16076851445020513759,16118767834768470277,16078648219221765810,6187796501083860565,18099397494526945423,7720961902550945551,16084146428308943090,16746175585606038629,9828507539822993313,6771907912236885471,15446767836631791798,12736988239257036255,12926984008266382010,3167822695273750006,530856009579561648,8493531421968791007,16912272102250117810,13090651806140685808,12732665189327927130,13057405873054768634,6772136068127783610,6770009055738322887,9646441230598791159,2030547502048501233,18398857603706856927,16088650030337967709,16070398039379800965,17399760473735234961,18434604951518969149,6029062563967268189,15712490354692268627,9612334631087895839,5906320784465878520,9754228063614249898,2259317760318627755,1576044562780544501,16097657238190946445,12373461840382887701,6771980480009494008,9265557034016213752,9409672772929019384,6439571966742060536,18037793892882355679,16116199387996076573,6771378502216053171,10799462985237913366,6771608302043134631,8493728827734089641,17968798007937293820,3052871113579210207,18052866342695183839,9405810315624995421,6365038223104720811,10907149542543339002,6771930161869391192,6771350107656530858,12135943736096848570,15735005386391725535,17666135411121948683,12913415912602249309,7364291125787179706,1960517542215016212,1993749084815176115,2476408885982836191,16076546615206082696,12360142339922853749,16105356646026181208,9634852754302038965,13398454334693695288,3313701405447101937,9574418878025686940,3631554453533751234,10042455104611791643,12935808957985349107,16121582583903805274,17417823411104513205,16117168887149685597,9993698175657619653,9707659057633928767,14258256233245728250,16117125484331434162,16071858190049735877,14258141431366387141,13450618616282472359,16115321168570163111,1948851235863569061,1857136344147292320,12377545075454843418,5604131380175480486,5335839628888766792,1606]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_7 : List (List Nat) := [[w8,w1,w3,w0,w2,w13],[w1,w3,w480,w4,w0,w2],[w1,w3,w4,w32,w0,w2,w13],[w1,w3,w4,w0,w13,w20],[w14,w1,w3,w4,w0,w2,w13],[w14,w1,w3,w4,w0,w13],[w1,w3,w4,w222,w0,w2,w13],[w55,w1,w3,w4,w0,w2,w13],[w55,w1,w3,w4,w0,w2],[w12,w1,w3,w4,w0,w2],[w24,w1,w192,w4,w0,w2],[w24,w1,w43,w4,w0,w2],[w1,w43,w3,w4,w0,w2],[w1,w43,w4,w0,w2],[w24,w1,w3,w193,w0,w2],[w24,w1,w3,w42,w0,w2],[w1,w3,w42,w4,w0,w2],[w1,w3,w42,w0,w2],[w24,w1,w3,w4,w0,w59,w2],[w1,w3,w4,w0,w59,w2],[w24,w1,w3,w4,w361,w0,w2],[w1,w3,w4,w0,w2,w13],[w24,w5,w1,w3,w4,w0,w2],[w24,w5,w1,w3,w4,w0],[w24,w5,w3,w4,w0,w2],[w24,w1,w73,w3,w4,w0,w2],[w24,w1,w4,w0,w25,w2],[w24,w9,w1,w3,w4,w0,w2],[w24,w9,w1,w4,w0,w2],[w24,w1,w7,w3,w4,w0,w2],[w24,w1,w7,w4,w0,w2],[w24,w23,w1,w4,w0,w2],[w24,w1,w3,w72,w4,w0,w2],[w24,w1,w3,w0,w26,w2],[w24,w8,w1,w3,w4,w0,w2],[w24,w8,w1,w3,w0,w2],[w24,w1,w3,w4,w32,w0,w2],[w24,w14,w1,w3,w4,w0,w2],[w104,w5,w1,w3,w4,w0,w2],[w5,w201,w1,w3,w4,w0,w2],[w201,w1,w3,w4,w0,w2],[w103,w5,w1,w3,w4,w0,w2],[w5,w199,w1,w3,w4,w0,w2],[w199,w1,w3,w4,w0,w2],[w157,w5,w1,w3,w4,w0,w2],[w5,w1,w3,w4,w0,w33,w2],[w1,w3,w4,w0,w33,w2],[w56,w5,w1,w3,w4,w0,w2],[w5,w88,w1,w3,w4,w0,w2],[w5,w1,w73,w3,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_7 : LevelN true s10_T 6 s10_d_6_7 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1167 [17354023014143804895,17962970647682303021,16070635644981822045,6770992575665796965,9646631640524775414,14582085659306647039,987941070630335967,17498137125925619903,5574877928156642653,5352147753452496095,3145067108339241898,12342196565825593668,13742135069315028447,12165875279609585568,6771206194565202655,17914578214739894023,9331789784546848093,12373461791447482815,17408065702865917407,16078568374684080733,6772417542299188437,16140159961695379421,12780649231457644773,17835907190724519391,16112856864108002141,11952305325051286485,9956999154675441141,17824668468017754559,11952437266286231467,1767842923994111478,16083451440661345503,5072237719076163717,16130818492924592520,6771766632303686579,10799500368538886038,14258304464919879154,2545978721862245883,2748566993874609762,12961308032039545633,5034974209443529254,13111986396478815088,16079510791260209186,6771024474130818789,2698257121605748862,12564473562026340786,16105662120330157554,12145616518044855637,2194140483950667231,8310132055980008226,16563988137432544115,12621955739961993007,5616687191284264438,17363029324204049084,3672086758141665117,17716975358528714207,6770869429524623796,9840187003592383359,6770915749652985311,2966453643398587038,16116285154677763624,6770918761226710261,16079718389357421150,8659903315638693365,2747203330371483103,4807387222160714278,1486506922789494571,8246834757273674886,5616704783460345506,17439871973106512588,17816361021346164845,17829871828204474477,495247013955207277,5386426052034558538,5616762279617755720,17717088769882316749,17862786787288505850,18172551164354813533,18218431661327125805,16069245887534064989,5987218302771786006,1648128304118590963,9326382080963210741,16114281838210899812,16071966639815552006,2419081707293482213,2808769995720453623,12368676758036906626,6364525529194302456,9303302565328084474,17779109477049650673,15195041818174230365,18309066697231693857,17447496771463938653,8262766051511693421,9306370881536071391,16114697925865645791,7922439259102769926,9594601971024060210,239015303132358367,9398443963233601247,17388519050497229287,7923931079312347501,4968357554456016786,12857205178519660255,6948473911922264871,17347064079856070136,17716947516597723757,13694880381014986227,7926324207322658271,5616576832704274192,17832677687095587302,16074312373495657069,3255538958728032822,18381125174096155871,12345331899212710509,16107031160402490707,9852290446890336325,5867619188737736704,9817053314703459512,17468890344690882271,10269860233982376583,17915440206916356231,10623419192964571501,18029844072894003319,3953902044096017261,1030758301856719148,17716909833118137274,12278618676597808917,18063716964675499743,18060620738225373805,17716884033954778701,7923135784359847494,17582173862079887636,4576886470389776493,16135937800297930233,16105274626445017061,16094842455397965668,3311631025740575558,16135638778865180500,7923281858957013093,3954023506143272866,16127511184233328826,18064903439126592469,11483612495657010285,16104633532188639004,3311108319671703078,16099003844721565454,3689915623744074210,7734124477849474150,3941128292990563179,13213463263036159667,8897783435711983431,7240503176108645880,7067279685008504147,1544157096600647606,18075113849508484831,7924000354590209389,3310538723992854357,3809875332754235182,14625716033388994334,18038851190367213279,6714297081470629229,5616412993508848607,6259956675429982003,17669081931460210174,16084164007075714669,7923633703818753126,7925830529510040694,1302003452882640774,18317511717153302239,16124696414392399469,12618028405957271348,18331585056229684924,14114103308686974871,1688269828688080368,5147037641028564703,8565661146001272305,7924002274440785398,8565731514857742199,10]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_8 : List (List Nat) := [[w5,w1,w4,w0,w25,w2],[w9,w5,w1,w3,w4,w0,w2],[w9,w5,w1,w4,w0,w2],[w5,w1,w7,w3,w4,w0,w2],[w5,w1,w7,w3,w4,w0],[w5,w1,w7,w4,w0,w2],[w5,w1,w7,w4,w0],[w35,w5,w1,w3,w4,w0,w2],[w35,w5,w1,w3,w4,w0],[w23,w5,w1,w4,w0,w2],[w5,w1,w3,w72,w4,w0,w2],[w5,w1,w3,w0,w26,w2],[w8,w5,w1,w3,w4,w0,w2],[w8,w5,w1,w3,w0,w2],[w5,w1,w3,w51,w4,w0,w2],[w41,w5,w1,w3,w4,w0,w2],[w5,w1,w3,w4,w32,w0,w2],[w5,w1,w3,w4,w0,w2,w20],[w5,w1,w3,w4,w0,w20],[w61,w5,w1,w3,w4,w0,w2],[w14,w5,w1,w3,w4,w0,w2],[w14,w5,w1,w3,w4,w0],[w1,w3,w178,w4,w0,w2],[w302,w1,w3,w4,w0,w2],[w9,w1,w4,w0,w2],[w166,w1,w3,w0,w2],[w1,w3,w4,w0,w2,w299],[w127,w1,w3,w4,w0,w2],[w1,w73,w7,w4,w0,w2],[w8,w1,w0,w25,w2],[w1,w4,w0,w25,w2,w20],[w14,w1,w4,w0,w25,w2],[w1,w4,w0,w29,w2],[w1,w91,w3,w4,w0,w2],[w150,w1,w3,w4,w0,w2],[w18,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w2,w113],[w94,w1,w3,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_8 : LevelN true s10_T 6 s10_d_6_8 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1126 [16074103545807463903,8553838387570539862,16347885696858830263,7340716230689177079,16120474293236064115,13652345368056608277,3942549041092980214,3568784982034920203,7750182525710758741,806341388243470047,16093734165410704235,6771310334107842182,16069010724980383558,16137925753128816982,17374718995889778790,16122620571922936157,3310622774530011201,1576110670800478110,4786762452664999411,18124419664891709151,5106859133686237293,6223406112420949497,12346158742822641515,7734574223609648491,16082221087425224533,13096291156387491990,4466412904409542133,16099216851984506700,7735894823666577814,6587403332715443935,12114106120042354399,16075156817677049600,17313489676898974195,16127124134791428461,3310904250043593025,1576145855206121422,1648148542421097970,7740377613861314445,13301064262114252511,7924812380370464245,7340824984049606585,16115126247409212913,5107074753125637782,17822678816275150270,16070934726120019309,7922296696404311958,17356772281055371050,2158825657442700794,16347850172326404074,7799667979160403453,18358043895024288991,7923422597668883053,12024481735013490538,13433668858135735801,12024569696027598683,17937324905110402494,17779796671819409517,9806709133383008605,3311759615365700437,16099163937974771710,7734568470749492102,8168956563645980462,17344118640689550815,13094058372966065773,4463334271855963637,7923441947052924812,7922196155133779755,16074304603360255835,17777029202813253558,16109760677498821485,1945585459126991542,7384525721743814129,16112821718092210043,16103688565761228164,13403396362613947830,7923686480463556085,7924005572974435274,16074747063257456619,1004679222132097921,10699385505557110767,14330203797832785812,17849937145949859314,16068962173788845661,16097674840049130822,17370795938184820582,16117325302985609565,7923914079198903940,9718688203781103378,16892430004697787898,17565972774226278111,12817150282788260973,14330290774322277878,16076046231463130693,17500733507093846611,7923721559669566961,16108370877952221052,2198586609939381013,13386632388746647263,18142433415309061622,15194958225517562989,17023030390988414461,16124977903416870111,7925991058996853638,13177265800564105212,12424863018343230974,12814675102120957407,10949331374400433654,17375359918016885471,7735053258353256045,9682165197390309087,17633527515961501407,16078168803274501229,16104148730532197846,7924319799376474246,17898958137894297501,16074040723232387355,11177370031842914305,17335727140120228575,16139614620974307181,1274287770546943174,1248433156684260831,7923633419987900127,15483183197229806781,2545978415797631116,2671019231457470050,16078152087008370472,806452185514710646,12901648778663952563,17429217474089217520,16140142377412055645,1964098500213736981,4468056758107170527,2166759303412975110,17881225344875111903,281157218150152045,8565718891532247326,4051041830662252584,5062351118011362808,17791152711091179798,14654101302497396589,18145307537827054421,1267602750936436525,16270161742561963507,16069966544189710129,3691393548598246898,17308143558589802207,10263126548552171117,13020000201521882847,685723563808186258,16077289788100127566,7924689237664726821,77052048047083703,18370991618595284703,8968600930688777533,1779236205216781279,1295647094714656479,16139755845590085105,17788953524595195878,8148695489277029873,12682901249166931679,15981955036283301362,18387629729171987637,2067453320899950047,16095704525316220639,12683226364480632566,7923152897415396852,17789112347813928831,5142534037105237498,1114324142896391903,17789020126610644766,13681081206944263675,7923152218817981940,4183619020474736479,1228931981424968459,7922206765624676533,16194652747944659167,2766936478101672480,9077042523930586612,2459103870716944896,826360013982999090,4647136519766869983,12901475596745519907,8601298061301071036,12955503398386435807,18037054984825326396,9075459690571186237,5859606992024963936,1517915815738542936,7922731381411488565,4463551276546155358,17417728712395061328,32893]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_9 : List (List Nat) := [[w1,w3,w4,w0,w16,w2],[w9,w1,w7,w4,w0,w2],[w35,w9,w1,w4,w0,w2],[w9,w8,w1,w3,w0,w2],[w9,w1,w3,w4,w0,w2,w20],[w9,w14,w1,w3,w4,w0,w2],[w134,w9,w1,w4,w0,w2],[w9,w1,w91,w4,w0,w2],[w109,w9,w1,w4,w0,w2],[w9,w150,w1,w4,w0,w2],[w102,w9,w1,w4,w0,w2],[w9,w1,w325,w4,w0,w2],[w18,w9,w1,w4,w0,w2],[w18,w1,w4,w0,w2],[w9,w1,w4,w0,w2,w113],[w94,w9,w1,w4,w0,w2],[w9,w1,w4,w0,w16,w2],[w1,w4,w0,w16,w2],[w9,w1,w0,w26,w2],[w9,w8,w1,w4,w0,w2],[w9,w8,w1,w0,w2],[w9,w1,w51,w4,w0,w2],[w41,w9,w1,w4,w0,w2],[w9,w1,w4,w0,w2,w20],[w9,w14,w1,w4,w0,w2],[w1,w7,w3,w47,w4,w0,w2],[w1,w3,w47,w4,w0,w2],[w45,w1,w7,w3,w4,w0,w2],[w45,w1,w3,w4,w0,w2],[w35,w1,w7,w4,w0,w2],[w1,w7,w3,w4,w0,w11,w2],[w1,w3,w4,w0,w11,w2],[w69,w1,w7,w3,w4,w0,w2],[w8,w1,w7,w3,w0,w2],[w1,w7,w3,w4,w32,w0,w2],[w1,w7,w3,w4,w0,w2,w20],[w61,w1,w7,w3,w4,w0,w2],[w14,w1,w7,w3,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_9 : LevelN true s10_T 6 s10_d_6_9 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1130 [278990668585548559,17453101169970241318,12767154277435884141,9075686412681022288,13549043404356706208,15023428589485179104,17788993337352852758,3680318113423286078,567228716700262449,567418909635935738,7924213146879651903,1720095223139393576,1239371147243754289,1720149760301454129,7025040476645432836,17348004248119300403,17309706085990367293,4102977443317444989,9074952294562267403,16110552310586739584,15848168390101305623,511122282813271553,3834029205515219128,807055499155517621,1097215706219413555,13942567965056762360,16084379239915290099,1720124163885219351,2873065713090158399,12735621055682654384,16074843552656555504,3678890257097470503,3611650450769588403,9075656119447354867,4046448201277366114,13764090195689206540,16082551129361251825,2873145979408611367,16071939698166280380,795753200597466407,16071951804828428255,89494195487502647,9075654290122481163,9075689474496529219,17510048130769220451,10483800125320754045,3315493798381059568,2157236432556198683,1948680997915591611,4025999504023171248,1720095223139991610,14014624807475415857,4267124623752769971,4463556753375854067,16076522932019781393,3478994699780308535,17458167759630349083,16128373212766482285,2157713088036925926,16113103162970464203,18119634087507702420,16093734211044755293,5178915812030068358,17417187632463773172,17633923365332546685,12948831836436123501,4465672932058591456,5178861867282849585,16071952496317214905,3824981809574906695,15311662333381827870,7025040476645470211,2009869817216708787,13224503471907279839,9074962258902416881,16191215503499266962,17513324114016198450,815501152587080829,3881833590751778783,16069037044819783157,13048353317308117591,14646232844279689392,4463267427200474610,5007423002423648173,3881930658938181599,3705884385894424055,16097410924674582239,16081240513545369431,17346555007813417303,12732464873819915645,16133439712907692880,17395117304717557591,12732166379375936381,12732599595067900081,5282143888348147889,16105819988113174017,74739162295432069,40952362930405857,8031463998616436747,10621703437296238487,16941961263000610783,461582701139275265,860607473562228703,18318355200457975775,9074963564557194365,9077119258980769669,11997008867763609494,17957504409583123961,16260367354576193629,16097129437886352177,15455787019273829463,16608712140228493791,341389760519952,16082607697912227807,8637634805844979831,8637831577448472370,16608700896009330164,17294181550899322640,6331907685352506237,9076556306499886861,12734006970024984806,5178927743150423536,4746608704631299544,9646527118148976125,18248014458913320438,8637641952671458527,13221989136420298506,15947085696283934193,814990942843745589,6115631549152485131,15527833051257601535,8637877138403583967,16105221904689729819,13221989139709032325,13057398737208468241,5905120346922506938,4127232001280971743,18066952096065172959,1469944514593415293,17665458635276018655,16069781605962997585,8112917189735658119,2766937185929482722,2671277234739248628,9718537249320423976,6376533056705479933,4001412219242759415,9790598954501048287,7924278423941630777,13294045923912441832,18109910005417936863,13744981643800381407,958698152318287352,9646666962305957362,12969113464430226937,18091379648270122932,3889797153251950067,18424393063823542239,17408628138195003517,17552743484520409469,17308833081730615677,17768916094010087805,9077367111535262077,16120617315189325961,54877447434137991,9075482086720012223,16076018868440469688,78417028909494935,9790544123917173936,5986295315136839691,6051443346892655443,6051652067231522643,5986782590017597493,872223858485]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_10 : List (List Nat) := [[w132,w1,w7,w4,w0,w2],[w1,w7,w47,w4,w0,w2],[w45,w1,w7,w4,w0,w2],[w104,w1,w7,w4,w0,w2],[w1,w122,w7,w4,w0,w2],[w147,w1,w7,w4,w0,w2],[w1,w174,w7,w4,w0,w2],[w1,w7,w4,w0,w11,w2],[w1,w4,w0,w11,w2],[w18,w1,w7,w4,w0,w2],[w69,w1,w7,w4,w0,w2],[w1,w7,w72,w4,w0,w2],[w1,w7,w0,w26,w2],[w8,w1,w7,w4,w0,w2],[w8,w1,w7,w0,w2],[w1,w7,w51,w4,w0,w2],[w41,w1,w7,w4,w0,w2],[w1,w7,w4,w32,w0,w2],[w1,w7,w4,w0,w2,w20],[w61,w1,w7,w4,w0,w2],[w14,w1,w7,w4,w0,w2],[w35,w1,w95,w3,w4,w0,w2],[w1,w95,w3,w4,w0,w2],[w35,w114,w1,w3,w4,w0,w2],[w114,w1,w3,w4,w0,w2],[w1,w7,w4,w0,w2],[w35,w1,w3,w4,w0,w81,w2],[w1,w3,w4,w0,w81,w2],[w35,w1,w3,w4,w701,w0,w2],[w35,w8,w1,w3,w0,w2],[w35,w1,w3,w4,w32,w0,w2],[w35,w14,w1,w3,w4,w0,w2],[w1,w4,w0,w37,w2],[w8,w23,w1,w0,w2],[w23,w1,w4,w32,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_10 : LevelN true s10_T 6 s10_d_6_10 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1122 [17416264192081034739,756041340217977213,9582920248988748595,17375977095241574367,12096417084068542813,3061872323521639219,16137556295151156723,7923122432471069219,9790573174467256074,8826482045583261173,3178960831960296363,17675391028266524491,9076260370556406109,16094314701993271210,16068857385603366775,17635999245959822759,9625845333626915709,12096445749233942719,17520093102581972469,16080786321028662109,9075799843467555990,16102457181424049995,3744600100152670135,17531169436356161539,12910551240333527565,11848397318237863409,13510220224174667743,9075665534024646131,7923966855400517691,338873323163418698,14402230150458372926,13969914586414440192,3205984268110004658,16070171539228591387,15101652778218689,5511825402218970608,14402349421558089695,16112012449344854839,17416264197893994150,7924337390694665341,16089983828628911006,9076362794227332007,18294711724348432299,12618872823924866381,8821982766698364413,12915336338596673503,1029957063121821492,16126402886050511867,9079195138361523655,2125121987419172877,11496384683417196511,17633602308222613694,5447470985716428349,17642815520446403807,16128338005308956029,7923862403897228421,10051328433384251225,18075161496991094751,15960186144430210429,10087357247686958987,16131071971586795487,12823682311039267399,13793949410913058292,16708132495981243893,17517595395535396660,4253614253475563901,4463545979957127135,3581375925869469570,12908580907197084443,9076080256055233332,683971793431513982,16089954113922725599,16093759725425785319,17631860682712281937,13020833662938110301,16090163541896900784,16708156561535843559,16099275685847006718,5408680163253547429,17632428029520246751,339098009751764093,17907631549421913264,12285241098011430781,12627880001333082079,16383521464393794750,12024445451171945978,17417908915063878076,12700007969191572605,16106829262605908644,17861057284438816759,17860994667360583161,2157241056700004490,14402470299128160124,9078632185723744256,16708148450437881757,16072493708100284427,16140758123552902647,2345806610733854728,17656607807458445535,639353427029155981,5367721246912974328,13526525796037666783,17536441601055735284,17885728480646104543,17041045664720451949,18219276822506358751,14879317803334069885,639312893777850368,13969896122046150908,14402235652531216296,12718172253464657397,14951370223598952356,16180862458273925120,1792292463976680952,7924255196752923520,9075008194145148825,16068853226441539700,16090132480876577048,17336007854679519768,17716399201414523245,13021228032076750205,5422771489521053872,18233068605883619551,9562858206091809165,18128923138721817784,2264738973350392205,16107432890735282143,9561283480984201752,18093456893872234376,16252924913521312141,2392712857882104,4466031838362132392,12108854811989768386,16070618049132661323,7922721110389289512,12645530878535914319,2158548826001563392,10871435916965306213,4503022280136031741,16126207047186577119,3712294628352718583,3942214433068580338,4464668342444841758,6019299830926663443,2945318138457515061,16082774242897515029,3633105886256740231,16099057126018156511,2766936633472352819,2455185885210250740,16087405572632814933,16100975747505451827,2945145212726277143,3315591048855019322,13570436183388107887,8168958029409312244,16071515228382696927,16077293583662396150,17733169309241181175,3737914251897182333,6772051403695447844,5872117543432806282,14019128794576984031,2945281363457996253,13020281561473762893,5302111760570077980,11713291706736441663,2945094636643518431,12678351962958233085,16069044541941739531,6680157664439039767,6008239442777136899,4464561515667518176,796003872539992063,5034755155756660959,1976509825561550321,4867813817008910816,9076223154654106336,825159245394545527,4098006793772459743,10230270559703141848,50540144014338979,952756700246307504,12968079040752181054,6769104462100319728,13177430727494852388,13779008302095397042,815686853168156848,5408272656010109109,824238856406818604,49587645544875487,9802941114047466283,49527114507]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_11 : List (List Nat) := [[w23,w1,w4,w0,w2,w20],[w61,w23,w1,w4,w0,w2],[w14,w23,w1,w4,w0,w2],[w1,w3,w4,w124,w0,w2],[w304,w1,w3,w4,w0,w2],[w165,w1,w4,w0,w2],[w8,w1,w3,w0,w2],[w1,w3,w4,w0,w2,w295],[w177,w1,w3,w4,w0,w2],[w30,w1,w3,w0,w2],[w1,w3,w0,w26,w2,w20],[w14,w1,w3,w0,w26,w2],[w1,w17,w3,w4,w0,w2],[w116,w1,w3,w4,w0,w2],[w110,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w2,w155],[w139,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w99,w2],[w8,w1,w3,w51,w0,w2],[w41,w8,w1,w3,w0,w2],[w8,w1,w3,w4,w0,w2,w20],[w8,w14,w1,w3,w4,w0,w2],[w98,w8,w1,w3,w0,w2],[w8,w1,w17,w3,w0,w2],[w1,w17,w3,w0,w2],[w19,w8,w1,w3,w0,w2],[w8,w116,w1,w3,w0,w2],[w102,w8,w1,w3,w0,w2],[w8,w1,w352,w3,w0,w2],[w110,w8,w1,w3,w0,w2],[w8,w1,w3,w0,w2,w155],[w139,w8,w1,w3,w0,w2],[w8,w1,w3,w0,w99,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_11 : LevelN true s10_T 6 s10_d_6_11 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1121 [10356304400598564794,13177399691574257887,13706951354002409587,801232507902822402,5250973474902120671,13258606671525017732,9430740482702740978,795875194798554618,5723508557332614024,8092395997813398987,17055326095365112503,17360452118500314608,15735006674294759821,13261961318863517407,16252071225394574464,1528188907133623793,16088787944020540913,5251022437946153032,2464966605825505417,17474636252995397222,10046952499671377037,3112747180208152337,3653254785711231968,2072182692417953579,3953962964318805790,2167040738105978365,5072775055042240404,16106101460829079881,2164285143690114501,18022862413618868225,10228381376507862045,6007037602803749316,1591478641198633304,16079740592301404689,4851992337605148488,17014020778876822630,17861014143876122079,12817357106634103764,3244155234014014963,6403878486713884475,9245313563948846579,12872658939002029279,10114517715180084723,988223233071199967,16167779657069354782,11986575854178005937,8470706535543429343,16114366142769323946,1878311178298132824,10228067137967776234,6404036816550551461,11650825224869245372,14097637997982147009,18117411504233221617,1270327475791453969,13970053098530675740,5107025206453055311,1266450022242579344,16541142427085739625,9186773228043094408,472308368987515196,1230158219642741289,10674130801125761382,10921086131724115442,2613047516438852649,14504480605883099359,3147873148928469825,16105467232003408924,8542757187543532904,7556903322467115231,7026042598717936472,7556798583188064353,5361780772247450185,9075512686519000132,17450637088634079302,17861086265698596493,17623818519724004043,6403912620698617485,4920259976470205519,16081796707657803999,17766124458084267367,4688603892286519519,3315345175969587012,16088984273242611460,18129707209082232,7385323699533268070,16108078875431270367,17984639429591565944,4815546213350786173,4814594055841972297,8709759888337107167,895652576491160649,17594419693553704747,11399419704930244493,10230376514117492633,6771606559329745335,10231466830099570668,17838179119892828391,16140758100486950393,16011105013165062456,13857005660521350081,10782988918060811487,17354023014142858719,16076845670029280365,4075181283134534024,10230287803160816025,9330889872476248408,39960203379632095,17988377414940024636,329963957273585805,9839789419475714736,3313860835324497396,12982543694515008739,6772438432284729165,16111203198299463445,10228963475767603464,7050541278735669672,11094773786515208470,639398328730244575,17584742299168116210,17593749498914675085,18014718364957069,10483799447006648543,10583529504759125983,13332449319634254123,17430067005726141330,8758925434355145101,17766124570572003551,2036954751878330591,18043635809010683380,11015726133481795725,16112072529127184788,14523538820019755672,10229936310023982585,652908557197959107,760530974795733257,16081017264343256564,10689168321726595752,16088065419227461855,13333152671720453032,10228963512861384594,2203853269649717562,4098170717414788592,18414442013]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_12 : List (List Nat) := [[w8,w1,w3,w0,w2,w20],[w8,w14,w1,w3,w0,w2],[w1,w3,w4,w148,w0,w2],[w265,w1,w3,w4,w0,w2],[w41,w1,w3,w51,w0,w2],[w1,w3,w4,w0,w225,w2],[w1,w3,w51,w4,w32,w0,w2],[w14,w1,w3,w51,w4,w0,w2],[w41,w1,w93,w3,w4,w0,w2],[w1,w93,w3,w4,w0,w2],[w41,w121,w1,w3,w4,w0,w2],[w121,w1,w3,w4,w0,w2],[w41,w1,w77,w4,w0,w2],[w1,w77,w4,w0,w2],[w41,w1,w3,w4,w0,w83,w2],[w1,w3,w4,w0,w83,w2],[w41,w1,w3,w4,w487,w0,w2],[w41,w1,w3,w4,w32,w0,w2],[w41,w14,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w117,w2],[w303,w1,w3,w4,w0,w2],[w65,w1,w3,w4,w0,w2],[w65,w1,w4,w0,w2],[w67,w1,w3,w4,w0,w2],[w67,w1,w3,w0,w2],[w14,w1,w3,w4,w0,w2],[w1,w3,w4,w32,w2,w20],[w74,w1,w3,w4,w0,w2,w20],[w74,w1,w3,w4,w0,w2],[w57,w1,w3,w4,w0,w2,w20],[w57,w1,w3,w4,w0,w2],[w1,w27,w3,w4,w0,w2,w20],[w1,w27,w3,w4,w0,w2],[w1,w27,w4,w0,w2,w20],[w1,w27,w4,w0,w2],[w162,w1,w4,w0,w2,w20],[w1,w3,w484,w4,w0,w2],[w14,w1,w3,w4,w0,w2,w20],[w14,w1,w3,w4,w2,w20],[w1,w52,w3,w4,w0,w2],[w52,w3,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_12 : LevelN true s10_T 6 s10_d_6_12 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1117 [7248854711274997983,7922629850036040036,7268792541257457468,1278580228415458815,17989874879964055775,578676318311262861,17427397774576232671,17836751946469464717,16079625253849662765,10232082554430553768,10227767653716975371,1286496717190922267,10227979073116528113,4692092063044919232,16088068559921290746,13321546175427245203,12305661523582931795,1922307925739858532,6134507597304925690,13321394188431286819,15339018584934867237,7556943062964861480,13321461210356092414,641338466697373255,10228416224530425418,5378763876405840779,7666260772148272970,16070551470038754980,5051460303323003320,4907311805954934751,5063938101820126642,17857299492762516254,4851846333094412621,1503943596338210427,8888816375943630335,8888945189842313051,4790558330511784159,2545978703550844407,3366686042731210338,17929357066676954657,10229213930224537933,12361805002924865520,13321436887896526324,17487552119883489103,12876635777836001149,17767790820812054578,16117624376037204301,3112515505076339285,361048247570122975,16081795137060865280,13321574290562777800,4789541925268721151,16102970090112097350,15332750324689480356,3872342958568886731,112015184439396575,6308967452994815165,13321479235710622820,10227869805814497735,12990207124259806220,16108406029601770992,9075818537600442648,2104271694774812788,5985624126102298398,7210549486095490899,3737895941431740639,1273718814029373804,13586784096606106962,2383013692547015137,2384429013420918495,5986780642410570507,16374509571475714229,1203317834296013235,5841647121038773041,2192673245388157265,15122835786819548063,16088368537310281212,4474263417849247189,16220713024178731231,4712472834821212449,17371557127509330278,17962969136043344269,12982551453732490381,3112824385491263762,17678281232601898795,16252486068381642077,10228436822148087283,5616584744870292227,14654101100633959891,6265000837628969813,13121482781427102143,9300007858279551260,11609656276706988318,16083284428245092575,5918433361032413763,17369695417593635381,2480112377267380813,2471899243341487602,8182469291735656482,2420675629410520567,10228194683314848735,5616347606513059885,2160724109136342515,4890906025441615654,7924237084593901046,5251058137313042398,18102316184543530482,1963498738919771634,4451491148681659359,12921132256345744947,13813529597204175665,7924228946090692081,16077162343486250988,18039444871189492214,16107269966130752141,15627312096256492760,16076502797066215222,17592431560118628577,15411185252773382733,3581483677961871242,15939073472756314907,10228154922431960059,9951752920493514645,18427126097494979000,6804368371245348733,17908297209236176378,12718213496659651981,3793203139734898816,7224541980791059765,9547055635654338122,10230902782163808763,10227975859117673293,4890809269032116093,1004831713173888907,16108520107202513752,2161520973645321313,9896061076432477998,11352998745535692280,16277203074316891750,10230798324851247137,16071952603959910708,18009206589227924696,6187697471005654413,10429809929660266633,10095064552526045451,1839900635693969592,62]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_13 : List (List Nat) := [[w101,w1,w3,w4,w0,w2],[w101,w3,w4,w0,w2],[w1,w131,w3,w4,w0,w2],[w1,w131,w4,w0,w2],[w1,w3,w154,w4,w0,w2],[w1,w3,w154,w0,w2],[w1,w3,w4,w0,w2,w20],[w61,w14,w1,w3,w4,w2],[w153,w14,w1,w3,w4,w0,w2],[w14,w1,w48,w3,w4,w0,w2],[w1,w48,w3,w4,w0,w2],[w56,w14,w1,w3,w4,w0,w2],[w14,w78,w1,w3,w4,w0,w2],[w78,w1,w3,w4,w0,w2],[w18,w14,w1,w3,w4,w0,w2],[w18,w14,w1,w4,w0,w2],[w106,w14,w1,w4,w0,w2],[w14,w1,w158,w3,w4,w0,w2],[w1,w158,w3,w4,w0,w2],[w110,w14,w1,w3,w4,w0,w2],[w14,w1,w3,w226,w4,w0,w2],[w1,w3,w226,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_13 : LevelN true s10_T 6 s10_d_6_13 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 555 [10228842873767678481,2482172149194940702,4464160004125367801,17370901491684073749,10230251077561209229,2167613366196892206,8750829285787169410,8686908080681513953,2441400192526010591,6043579120891408907,3834904508562288914,3535523083212403483,13214088091372030731,16077308970708901361,1959544320582781525,4473494141402420497,5301935856659052682,1349410016514560851,10701711695591597585,16110619474661654111,6769440085322798568,1453302875124893877,3136777541517827902,1821777935767849183,5616695274510809630,6004959525827252531,1261431282339156312,17892271118168788465,6043726353312743053,423231222480296068,16780177916279868926,10228452443401281403,15483259099481169870,16117558156886707701,11969995723649907764,16097340573557579629,7925303864193840932,16091635106328403878,3809905949107638776,14374913827266527509,18039413999123179743,18024777445826292365,16086732468687717197,16082228868430034168,10228175000943949304,7885236019880116095,7073176852291211746,2964739757359186534,17297748315527610897,17429636779164393951,8298128430054460781,5295659193330260191,17933154206752688907,13802956610167799290,18152003585811965919,16095739672237428365,15627455032737250552,18330177472857144823,16104148775234139453,13247583817319709784,13678829409283247604,18210086150394999532,18296119188233609069,10200075568837775245,6771254260165970939,800389471602663389,14642766503745214687,17416315830402348767,3719249808555218237,12778142868217160669,10229411492264719164,3156897967081381887,14635650043295429660,4738950133694138847,12877008536424633427,7224534839903878642,7956186773152796]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6 : List (List Nat) := (((s10_d_6_0 ++ (s10_d_6_1 ++ s10_d_6_2)) ++ ((s10_d_6_3 ++ s10_d_6_4) ++ (s10_d_6_5 ++ s10_d_6_6))) ++ ((s10_d_6_7 ++ (s10_d_6_8 ++ s10_d_6_9)) ++ ((s10_d_6_10 ++ s10_d_6_11) ++ (s10_d_6_12 ++ s10_d_6_13))))
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := (LevelN_append (LevelN_append (LevelN_append s10_l_6_0 (LevelN_append s10_l_6_1 s10_l_6_2)) (LevelN_append (LevelN_append s10_l_6_3 s10_l_6_4) (LevelN_append s10_l_6_5 s10_l_6_6))) (LevelN_append (LevelN_append s10_l_6_7 (LevelN_append s10_l_6_8 s10_l_6_9)) (LevelN_append (LevelN_append s10_l_6_10 s10_l_6_11) (LevelN_append s10_l_6_12 s10_l_6_13))))
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 564 = s10_d_6.length := by decide +kernel
def s10_d_7_0 : List (List Nat) := [[w38,w1,w3,w4,w0,w2],[w50,w1,w3,w4,w0,w2],[w34,w1,w3,w4,w0,w2],[w1,w3,w22,w0,w2],[w6,w1,w3,w4,w0,w2],[w6,w1,w3,w0,w2],[w60,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w15,w2],[w21,w1,w3,w4,w0,w2],[w31,w1,w3,w4,w0,w2],[w12,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w2,w13],[w24,w1,w3,w4,w0,w2],[w5,w1,w3,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_0 : LevelN true s10_T 7 s10_d_7_0 := levelStep_fast (nl := 564) (nx := s10_x_6) (decHints s10_P 1013 [7783916023402316261,3454808728494220736,13911373024125833751,14045651974517780729,6796037125083147304,275247473093465532,16538049126952603438,17803574165853199809,4528216537762689957,3315465010150339135,5827504258827647279,6049842895519092596,18194311646512284133,1801429464440651,17376927426753332485,2388612039073030019,6855992519810742591,15561034154242935036,3039668006221415666,585219470091483951,14712803487291147456,8355899144779659551,11813275734725595382,17428999183444144687,7867540479760203955,7375766163117776686,1471972703597821958,10338028290110226655,1005678146343203857,7052892163247497160,17595463671923764607,1006202350665260856,3315465191222493033,7052822893789024479,7318180519574135951,17339104495042936678,17297832927750578024,13792852157392701965,11592208230000496123,17074832429636259323,13829426079849852672,6561169272645291519,1006993750372036831,18387919239514288283,17397174411282804932,1536257235423870888,7018330173018140949,5712522424653934353,8246895820179185181,1004734808316252050,15050800985119318508,18198832890279759344,5552365757217058061,10096535344666964961,13407175979890052108,10312892261234353405,1006677073388967165,14546222026038595517,1012746481076063664,4471497052677857503,16091579512509035788,1004515811907991008,1007364717586264462,7907723772571808190,8650851800534933727,2237716012360331487,18235032000386883547,16091095323414229268,3240323299347920368,18154256040877224159,8441292848251391757,17225704243892973791,7998425923305038438,11466621038764178682,8029072951096593650,17595329616529532715,2394209749379781099,8770090989328463823,17414568528953415659,8363711668317790493,11514855217700344287,2157765099605839638,6133359117424456113,16276323501057446225,1162455455580427873,12734704541188845374,17550405906454234096,16082950141190005243,10426889077924951073,17345651208524914955,2440737805016435477,17915075095573946267,2440798326859424285,7090358090653581103,2158123480877232735,17465836718813811267,3593667986752495401,17484094916532840234,12745104429219264781,2440806904146390820,17507457892586036723,17850989225680203657,1449578820798117684,17401756538122471415,13349196828952738745,18139164353346412027,16133052738717074461,17604816871794736961,17703895790044510882,2440888307901529101,17939803456813604340,11753821494314426329,12921354734292565663,12350310536859426298,17965386151384011231,2160244931594593565,18397732127928299461,2158819767372744221,16084076079418832150,7052543045430604897,8511230091557045894,18041947418063812600,14275831937963767325,17499297248562733535,7052479851502100361,1665751809067918687,2765966276024234463,8205372832259104678,2161533368628932902,8246837614919778711,7714092838835466146,17909111827719185650,8205495977678856153,2159448662242444541,18219057334418792439,16117837055614531613,9991378570114365057,6892792182986629032,5744374286200596982,9358418581696239287,2159048756678310653,16280821744301891576,18226313197096505823,16581678095781681437,13195462203109239804,13797637264722600439,10366457245224376567,5043590704087910910,14347900454378796639,2159115066731753951,10511249761470737257,2160480836055332537,16134460085611126729,17849083681163362193,11664177118173310839,17843788919772936117,16116727174498585117,3390962593]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1 : List (List Nat) := [[w1,w73,w3,w4,w0,w2],[w1,w4,w0,w25,w2],[w9,w1,w3,w4,w0,w2],[w9,w1,w4,w0,w2],[w1,w7,w3,w4,w0,w2],[w1,w7,w4,w0,w2],[w35,w1,w3,w4,w0,w2],[w23,w1,w4,w0,w2],[w1,w3,w72,w4,w0,w2],[w1,w3,w0,w26,w2],[w8,w1,w3,w4,w0,w2],[w8,w1,w3,w0,w2],[w1,w3,w51,w4,w0,w2],[w41,w1,w3,w4,w0,w2],[w1,w3,w4,w32,w0,w2],[w1,w3,w4,w0,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_1 : LevelN true s10_T 7 s10_d_7_1 := levelStep_fast (nl := 564) (nx := s10_x_6) (decHints s10_P 918 [16506231523614847249,17532264970067062273,1542797326020457757,16069131569916312309,1232611844231090353,2158725148921503217,135440046131111227,2184682323497000750,2161571549912365471,16149433597352337529,2157605880648413009,13771781047205098859,12816975592730336752,3842978270958080345,2158274383707812319,17502602637447465931,11308785913243558080,6847756217138552305,16095391545130569815,2163240413582155441,17373794384184656351,16090268501454826525,17296006059275449793,13970056221610576925,16130800936755890938,11028735718125076161,2157695851346989855,10511146572271705876,2098107535668932633,16073414268878134768,15122961336027256017,11321478618560667126,16164530553745667315,1287851432616129266,5899562808328026610,16094618083139648728,16074191908942928593,16117008624431004625,17678041774974901713,17574711634785811229,1067879906637360413,16275743100349046574,5628923260720520689,130688425026511327,716864950206370015,2160214352474608095,10511181756710903701,2157232888215051772,16275919022109876110,16005224361335070203,16140371035166733653,2157373686894424305,2158897537801383999,10312663769413705583,16118134517662347743,932772179003530225,16131645311994430976,5908474207286542065,2086240708715536462,5899580680315343327,17718842216179425163,16153948770866166557,9804386909949013489,3338014908268806879,5552374562438312415,18023932723201630431,45563108958265111,17654918877974552350,16176980400443187245,1874305693454897425,2160495397797047905,22605960325238566,80503932047076849,206991180895755760,17370894133481268844,16149367192660926509,206935105199501073,9180620771551029247,16069377900786163207,16075247223580790753,16714017519356022802,3312811002233433593,4748507047711998001,1359881559851930335,3341906347964948374,14551637248897390783,6946150930722349535,68080663079870510,17755020615353767454,3310604419789656365,1360035607922007985,16069456961706470910,3311946872963203362,2512817474418958130,11510653029429806038,17906838831626313494,873122947567536669,2242228366843433439,3310497767138274800,12195538748455121266,7101976651028308703,15920770998517206830,11664229181767229919,17428963977064677381,3311867597816868125,1359889325153666738,16081905749651775908,2512914936787004194,4626005998509514574,158434210380284127,3310201998515655966,5993711965039359555,8299560249229456095,7420172067001099873,2160639166867763423,16149451307715889332,2162838186151976433,7719978342881817062,1122291277605560110,17992436644244926648,3310606618807315883,17825774833518240179,833362501547563037,3310641803183608081,17428927388034617811,1514017663358988468,3665681825542837777,3665821394802710047,1756141089346216344,12186542678492585758,1004609414627304239,9191074841020718911,4818739579825807235,16137796236801748466,12825031879257093186,5556863330223332863,18426625149262241265,16101545103463505965,14636127423350831170,84998938845640187,12288249095050105567,1632012666212664031,18063862216248100337,73478898733]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_2 : List (List Nat) := [[w61,w1,w3,w4,w0,w2],[w14,w1,w3,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_2 : LevelN true s10_T 7 s10_d_7_2 := levelStep_fast (nl := 564) (nx := s10_x_6) (decHints s10_P 155 [2170527074789224929,1536256428991337183,2167166964050293013,6137830503942807910,17343560143218799329,17766590851968906509,11664192073249186216,16086313305969397242,206896788490023393,8443673026641935895,3312770119343035103,5971719289874603941,17667056545140387324,18209684608440250847,2751120354349221421,7045349733337096927,13473274019905299167,18211633505469092575,11592015147098451811,16077797133179225074,2160146584201723713,14681112590422237096,13970002345664301852,17428699789085449714,1730191270374931639,2512921927972216604,2059039971207208728,527729373600198417]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := (s10_d_7_0 ++ (s10_d_7_1 ++ s10_d_7_2))
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := (LevelN_append s10_l_7_0 (LevelN_append s10_l_7_1 s10_l_7_2))
def s10_x_7 := toC16 s10_d_7
theorem s10_n_7 : 32 = s10_d_7.length := rfl
def s10_d_8 : List (List Nat) := [[w1,w3,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 32) (nx := s10_x_7) (decHints s10_P 48 [17563867943604606428,1220492339464056817,12418893010304438172,17671371839921701391,7664989075549462400,3743124529171359311,2351]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 9 := lowSearch s10_B s10_l_8 (by decide +kernel)

def s11_T : Nat := 15632215174141946402
def s11_R : List Nat := [0,1,2,3,4,5]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,33,37),(3,3,11),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,9,[1,2,4,0,5],false) := mkSlice (w := 8) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(18374966859414961920,9,[1,2,4,0,5],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,11,16,31,37,47,60,62],[0,3,18,23,30,33,36,44,45,58])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,2048,65536,2147483648,137438953472,140737488355328,1152921504606846976,4611686018427387904]
def s11_QM : List Nat := [1,8,262144,8388608,1073741824,8589934592,68719476736,17592186044416,35184372088832,288230376151711744]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_9 : List (List Nat) := [[w1,w3,w4,w0,w2,w702]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_9 : LevelN true s11_T 9 s11_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [208864]) s11_cfg (LevelN_nil true s11_T 8) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 10 := lowSearch s11_B s11_l_9 (by decide +kernel)

def T_raw : Nat := 15632215174141946402
def wit : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [8, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s11_T) (V := 12) (p0 := 1) (p1 := 33) (p2 := 37) (p3 := 45) (by decide +kernel) (by decide +kernel) s11_B (by change LowN true s11_R s11_T 10; exact s11_L) h hlt

end PEqualNP.Outside.V_meta_130033__k12

theorem PEqualNP.Outside.V_meta_130033__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15632215174141946402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15632215174141946402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130033__k12.upper, PEqualNP.Outside.V_meta_130033__k12.lower⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133308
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18446744069414584320
def w5 : Nat := 18374966859414961920
def w6 : Nat := 18446727516610621680
def w7 : Nat := 17216961135462248174
def w8 : Nat := 18413248040372076424
def w9 : Nat := 9838263505978427528
def w10 : Nat := 66992066674950382
def w11 : Nat := 4919131752989213764
def w12 : Nat := 1085086035472220160
def w13 : Nat := 18446744073692839680
def w14 : Nat := 18442521884633399280
def w15 : Nat := 18442520853841248000
def w16 : Nat := 264913582878960
def w17 : Nat := 2459565876494606882
def w18 : Nat := 17940362863843014904
def w19 : Nat := 18446612720724707464
def w20 : Nat := 1012762419733073422
def w21 : Nat := 262705969688302
def w22 : Nat := 17361376567555522560
def w23 : Nat := 71777214277877760
def w24 : Nat := 57421771435671756
def w25 : Nat := 4294963440
def w26 : Nat := 18446742978492890880
def w27 : Nat := 18432388630850633676
def w28 : Nat := 18422818335611355050
def w29 : Nat := 8102099357864587376
def w30 : Nat := 16204198715729174752
def w31 : Nat := 8608349214746279936
def w32 : Nat := 17216698429492559872
def w33 : Nat := 17216945682169913568
def w34 : Nat := 18446744071705233544
def w35 : Nat := 4008636142
def w36 : Nat := 71776119077928960
def w37 : Nat := 8608472841084956784
def w38 : Nat := 47851476196393130
def w39 : Nat := 8574984534393648896
def w40 : Nat := 17149969068787297792
def w41 : Nat := 225176545447116
def w42 : Nat := 8608480565726806016
def w43 : Nat := 18446727512315658240
def w44 : Nat := 17216961131453612032
def w45 : Nat := 7378697629483820646
def w46 : Nat := 67555025218437360
def w47 : Nat := 187647121205930
def w48 : Nat := 18444773237771009928
def w49 : Nat := 14757382013288497344
def w50 : Nat := 18446650250148948650
def w51 : Nat := 18446687779573189836
def w52 : Nat := 18085043209519168250
def w53 : Nat := 868082074056920076
def w54 : Nat := 17940239237504338056
def w55 : Nat := 3689345503322124336
def w56 : Nat := 3941671877083374
def w57 : Nat := 71777149870080240
def w58 : Nat := 18229723555195321596
def w59 : Nat := 18446736347063384312
def w60 : Nat := 15453292334606
def w61 : Nat := 1013009672410427118
def w62 : Nat := 723401728380766730
def w63 : Nat := 3472328296227680304
def w64 : Nat := 13889313184910721216
def w65 : Nat := 18444773718807347192
def w66 : Nat := 11574427654092267680
def w67 : Nat := 18446744073456844800
def w68 : Nat := 3688504376926679856
def w69 : Nat := 8606510212828919664
def w70 : Nat := 17213020425657839328
def w71 : Nat := 12297641735351828480
def w72 : Nat := 3689292520605548544
def w73 : Nat := 3940709804408846
def w74 : Nat := 18446463479201071308
def w75 : Nat := 18394107449893519172
def w76 : Nat := 14738254668489084040
def w77 : Nat := 12288259087233755784
def w78 : Nat := 18446586229366419568
def w79 : Nat := 18446709855705096416
def w80 : Nat := 6148820867675914240
def w81 : Nat := 14757170082422194176
def w82 : Nat := 5787213827046133840
def w83 : Nat := 18441958926089912302
def w84 : Nat := 18384537154654240546
def w85 : Nat := 3684563667122271010
def w86 : Nat := 281105609588650
def w87 : Nat := 14719114078010526788
def w88 : Nat := 6144129543616877892
def w89 : Nat := 12259548201515919906
def w90 : Nat := 17365599787422842880
def w91 : Nat := 18446727516593909760
def w92 : Nat := 18374950366757253360
def w93 : Nat := 4223219867320320
def w94 : Nat := 273744035641592
def w95 : Nat := 1085094865924982792
def w96 : Nat := 17868014964358770928
def w97 : Nat := 18446744009285042160
def w98 : Nat := 281406257299440
def w99 : Nat := 18446463633819894000
def w100 : Nat := 18374967890207113200
def w101 : Nat := 18379188984066604800
def w102 : Nat := 1085102528146640640
def w103 : Nat := 17365863605790044400
def w104 : Nat := 17364755143450165452
def w105 : Nat := 18374388447579140336
def w106 : Nat := 18446478056320077326
def w107 : Nat := 17361656934430736126
def w108 : Nat := 9570295239278626
def w109 : Nat := 14766965554206919918
def w110 : Nat := 12297818344407081120
def w111 : Nat := 6148909172203540560
def w112 : Nat := 14757432788391882478
def w113 : Nat := 18446744073701752712
def w114 : Nat := 33496033329676288
def w115 : Nat := 66992066659352576
def w116 : Nat := 38281180957114504
def w117 : Nat := 18445899429735890892
def w118 : Nat := 3378575894642892
def w119 : Nat := 19140590478557252
def w120 : Nat := 12316969972951591662
def w121 : Nat := 18446743562608443272
def w122 : Nat := 1022202216686
def w123 : Nat := 15597806
def w124 : Nat := 10344636989198796936
def w125 : Nat := 16204214169021509358
def w126 : Nat := 1083959766197927850
def w127 : Nat := 18413248057551945612
def w128 : Nat := 17940089119807373312
def w129 : Nat := 506373483220369408
def w130 : Nat := 1012746966440738816
def w131 : Nat := 17433715636587003904
def w132 : Nat := 18422801799987261600
def w133 : Nat := 2815479912202410
def w134 : Nat := 18389305796714557488
def w135 : Nat := 12297791853048793224
def w136 : Nat := 18445336333753450410
def w137 : Nat := 17216956720235866858
def w138 : Nat := 9838267921204808844
def w139 : Nat := 18374967735588290508
def w140 : Nat := 4294965496
def w141 : Nat := 18444772653655457536
def w142 : Nat := 8606509731792582400
def w143 : Nat := 18446744069414587918
def w144 : Nat := 18442802328818024192
def w145 : Nat := 17213019463585164800
def w146 : Nat := 66992049495081194
def w147 : Nat := 17361517854799724672
def w148 : Nat := 123626338676848
def w149 : Nat := 10344486871501832192
def w150 : Nat := 9838387132317104376
def w151 : Nat := 2242511139975921664
def w152 : Nat := 247252677353696
def w153 : Nat := 17361394228461047824
def w154 : Nat := 17216713882784894478
def w155 : Nat := 15987163847729205456
def w156 : Nat := 4919127337762832448
def w157 : Nat := 57421917464559854
def w158 : Nat := 18422818189582466952
def w159 : Nat := 17216958927849057516
def w160 : Nat := 9838265713591618186
def w161 : Nat := 17072280789786094828
def w162 : Nat := 14902075604643794638
def w163 : Nat := 17216923606038006988
def w164 : Nat := 12295014589755599520
def w165 : Nat := 6147507294877799760
def w166 : Nat := 14754017507706719424
def w167 : Nat := 14468034567615334600
def w168 : Nat := 18378344610675883788
def w169 : Nat := 17361650311591164152
def w170 : Nat := 18446463187143295112
def w171 : Nat := 1084821113299406606
def w172 : Nat := 281397667364846
def w173 : Nat := 225322574335214
def w174 : Nat := 18084480250975681272
def w175 : Nat := 18446650104120060552
def w176 : Nat := 150117696964744
def w177 : Nat := 37529424241186
def w178 : Nat := 75058848482372
def w179 : Nat := 12297904441321516782
def w180 : Nat := 18442521403597062016
def w181 : Nat := 18446744073456877696
def w182 : Nat := 18446744073591586816
def w183 : Nat := 17867881403642806272
def w184 : Nat := 9838254677529981168
def w185 : Nat := 506504836087283712
def w186 : Nat := 18413248006012338048
def w187 : Nat := 18446736345059068040
def w188 : Nat := 18442520922560724752
def w189 : Nat := 18446744073456848912
def w190 : Nat := 18446744073473687552
def w191 : Nat := 18374386239730089984
def w192 : Nat := 1229781838449340656
def w193 : Nat := 1013009672174567424
def w194 : Nat := 18379752002739633936
def w195 : Nat := 14754055028541026016
def w196 : Nat := 6147544815712106352
def w197 : Nat := 9259665749612490992
def w198 : Nat := 33496003272704112
def w199 : Nat := 31525678435270768
def w200 : Nat := 33495522236366848
def w201 : Nat := 9838254675525664896
def w202 : Nat := 1157690018086580464
def w203 : Nat := 66992006545408224
def w204 : Nat := 63051356870541536
def w205 : Nat := 66991044472733696
def w206 : Nat := 1229781834440708112
def w207 : Nat := 2459002917951119904
def w208 : Nat := 2459563668881416224
def w209 : Nat := 13524516048731159472
def w210 : Nat := 13527600178847789232
def w211 : Nat := 18085043209502784000
def w212 : Nat := 57984729979158734
def w213 : Nat := 18442428082547632800
def w214 : Nat := 18422255377067868072
def w215 : Nat := 17578661999636706048
def w216 : Nat := 18442296759627559728
def w217 : Nat := 17216398176918761196
def w218 : Nat := 9838826464521914506
def w219 : Nat := 4919140583441976396
def w220 : Nat := 18422818292661682080
def w221 : Nat := 15987177093408349404
def w222 : Nat := 2459574706947369514
def w223 : Nat := 13527611216913742522
def w224 : Nat := 18389322289388977968
def w225 : Nat := 18422817605466914560
def w226 : Nat := 71776849222369450
def w227 : Nat := 12153149036796881064
def w228 : Nat := 9982943851654580874
def w229 : Nat := 9838301035402668714
def w230 : Nat := 18389322083230547712
def w231 : Nat := 11574438692158220970
def w232 : Nat := 14974412466062085324
def w233 : Nat := 1083695196212432650
def w234 : Nat := 17365019232399323388
def w235 : Nat := 4957412933946328268
def w236 : Nat := 13892690936171643084
def w237 : Nat := 504410854964332288
def w238 : Nat := 1008821709928664576
def w239 : Nat := 280521494036258
def w240 : Nat := 18446462895085518916
def w241 : Nat := 868084281670110734
def w242 : Nat := 18446744073591621768
def w243 : Nat := 4160221424
def w244 : Nat := 1970835938082816
def w245 : Nat := 17363347403493605376
def w246 : Nat := 18446727516602822784
def w247 : Nat := 18413231513345716464
def w248 : Nat := 18446736347055585416
def w249 : Nat := 235859694
def w250 : Nat := 4278120688
def w251 : Nat := 17365318239431688192
def w252 : Nat := 18379735510080811248
def w253 : Nat := 18446727516595023888
def w254 : Nat := 3941671876165632
def w255 : Nat := 15453307932398
def w256 : Nat := 18446744043644780536
def w257 : Nat := 281440617037816
def w258 : Nat := 18446463084064079984
def w259 : Nat := 18413248521408413688
def w260 : Nat := 18415218365209509768
def w261 : Nat := 1085102562506379016
def w262 : Nat := 17363611805975834864
def w263 : Nat := 17363628951485284488
def w264 : Nat := 18408446370013245552
def w265 : Nat := 17865910567822194432
def w266 : Nat := 8608480537666353008
def w267 : Nat := 8608349695782617200
def w268 : Nat := 69806378356048008
def w269 : Nat := 504534000266671872
def w270 : Nat := 2252383929761928
def w271 : Nat := 18408462862687666032
def w272 : Nat := 8608472839080640512
def w273 : Nat := 2004316272
def w274 : Nat := 8104069682702020720
def w275 : Nat := 18370444568088866304
def w276 : Nat := 1085085958162808814
def w277 : Nat := 18441942373285949664
def w278 : Nat := 18446463565100417248
def w279 : Nat := 18446462663157284878
def w280 : Nat := 60129542158
def w281 : Nat := 17365582130813268208
def w282 : Nat := 17361641541267943678
def w283 : Nat := 66991104602275854
def w284 : Nat := 63051417000083694
def w285 : Nat := 17216961075332706016
def w286 : Nat := 17216699391565234400
def w287 : Nat := 1009068000533343744
def w288 : Nat := 18378908531292045294
def w289 : Nat := 18446462525718331374
def w290 : Nat := 18441958865960370144
def w291 : Nat := 17216945678161281024
def w292 : Nat := 4008632544
def w293 : Nat := 15457300967150
def w294 : Nat := 16208139365404041440
def w295 : Nat := 1081707382268165922
def w296 : Nat := 18384520653389885472
def w297 : Nat := 18443083949823688482
def w298 : Nat := 563095982440482
def w299 : Nat := 17362502759520403524
def w300 : Nat := 18427586943311933616
def w301 : Nat := 18443647045806128964
def w302 : Nat := 1126191964880964
def w303 : Nat := 18228544380513864840
def w304 : Nat := 3708486076620812400
def w305 : Nat := 868857100905663726
def w306 : Nat := 14766952299937841376
def w307 : Nat := 18084391809009101448
def w308 : Nat := 6158479458852884592
def w309 : Nat := 724704529400900334
def w310 : Nat := 12316958917705769184
def w311 : Nat := 14756269067002760328
def w312 : Nat := 3689067266750690082
def w313 : Nat := 14757958354950081774
def w314 : Nat := 14755142875037879364
def w315 : Nat := 12297266286490593928
def w316 : Nat := 6148633143245296964
def w317 : Nat := 12298955574437915374
def w318 : Nat := 12295576998543272482
def w319 : Nat := 18377218693588909832
def w320 : Nat := 18446471433480505352
def w321 : Nat := 17363893315312349432
def w322 : Nat := 18374967443530514312
def w323 : Nat := 8608480567723325184
def w324 : Nat := 9871759539308103816
def w325 : Nat := 71495735022846206
def w326 : Nat := 280366875213566
def w327 : Nat := 1085101488764554766
def w328 : Nat := 71777141280145646
def w329 : Nat := 17216961135446650368
def w330 : Nat := 17149969068802895598
def w331 : Nat := 66429108131463404
def w332 : Nat := 6510615555426900570
def w333 : Nat := 17723248521768181920
def w334 : Nat := 12442509728149187756
def w335 : Nat := 11595820078744772844
def w336 : Nat := 17072196900484849824
def w337 : Nat := 18084855562397962320
def w338 : Nat := 14612714913291487946
def w339 : Nat := 18084988019189401800
def w340 : Nat := 14756269341880667336
def w341 : Nat := 3689067335470166834
def w342 : Nat := 281449206972410
def w343 : Nat := 14757390843741259976
def w344 : Nat := 3689347710935314994
def w345 : Nat := 71777192819753210
def w346 : Nat := 18014673391599680250
def w347 : Nat := 778571665642490574
def w348 : Nat := 723618074473451214
def w349 : Nat := 8319081243147980880
def w350 : Nat := 18206079296368868520
def w351 : Nat := 14954993707731570570
def w352 : Nat := 18422762114489437320
def w353 : Nat := 14738310889611001770
def w354 : Nat := 17339139675023015850
def w355 : Nat := 868645032600407054
def w356 : Nat := 66991920646062284
def w357 : Nat := 6149008514797120170
def w358 : Nat := 16927554084232937664
def w359 : Nat := 12316782909945938124
def w360 : Nat := 12297866911897275596
def w361 : Nat := 18229630835441313960
def w362 : Nat := 14757357729543400106
def w363 : Nat := 868260890725363374
def w364 : Nat := 57608834441325294
def w365 : Nat := 18442334280461866320
def w366 : Nat := 8463724059399893040
def w367 : Nat := 12297923206022496000
def w368 : Nat := 6196672708933386240
def w369 : Nat := 4340410370284600380
def w370 : Nat := 17578605705516269760
def w371 : Nat := 18229498378649874480
def w372 : Nat := 18446462654567350284
def w373 : Nat := 18374966910954569484
def w374 : Nat := 936481537074662412
def w375 : Nat := 18413810998915563402
def w376 : Nat := 1139130107186577612
def w377 : Nat := 3689517697150995660
def w378 : Nat := 3689573991284014848
def w379 : Nat := 14771526401451098112
def w380 : Nat := 18442465603381939392
def w381 : Nat := 18413248186400964522
def w382 : Nat := 18377782339327164330
def w383 : Nat := 70932570320928972
def w384 : Nat := 18420003585843593130
def w385 : Nat := 58266196366000332
def w386 : Nat := 578721382704613384
def w387 : Nat := 18374403900871474942
def w388 : Nat := 18446725308997431022
def w389 : Nat := 17506321826814554866
def w390 : Nat := 144680345676153346
def w391 : Nat := 18446500132451983906
def w392 : Nat := 17651002172490708212
def w393 : Nat := 289360691352306692
def w394 : Nat := 18446537661876225092
def w395 : Nat := 5497853135693827148
def w396 : Nat := 18420003542893920160
def w397 : Nat := 18446639212082995360
def w398 : Nat := 3617008641903833650
def w399 : Nat := 18445336677350834170
def w400 : Nat := 70369817935872250
def w401 : Nat := 18446738554676574970
def w402 : Nat := 275951648832250
def w403 : Nat := 18085043205308416000
def w404 : Nat := 4210752250
def w405 : Nat := 14178673876263027908
def w406 : Nat := 18377781652132396810
def w407 : Nat := 2814792717434890
def w408 : Nat := 18446473641093696010
def w409 : Nat := 11038065953290
def w410 : Nat := 15914838024376868060
def w411 : Nat := 10127624197330734220
def w412 : Nat := 18397485201154441040
def w413 : Nat := 18446550907555369040
def w414 : Nat := 17339123139398922400
def w415 : Nat := 18422537230001766400
def w416 : Nat := 18446743708637331370
def w417 : Nat := 17364456273855836410
def w418 : Nat := 18446463333172183210
def w419 : Nat := 730144440490
def w420 : Nat := 4919281870686178508
def w421 : Nat := 18085032171453214960
def w422 : Nat := 14757320200119158920
def w423 : Nat := 3689330050029789730
def w424 : Nat := 1085097073538173450
def w425 : Nat := 14757245141270676548
def w426 : Nat := 17361652519204354810
def w427 : Nat := 18374967589559402410
def w428 : Nat := 15987159432502824140
def w429 : Nat := 9838338564826909900
def w430 : Nat := 17723336826295808240
def w431 : Nat := 18398892232440938240
def w432 : Nat := 16927600444109941482
def w433 : Nat := 3038287259199220266
def w434 : Nat := 18429010879589711808
def w435 : Nat := 18446674533894045888
def w436 : Nat := 6076574518398440532
def w437 : Nat := 18445899635894321148
def w438 : Nat := 70932776479359228
def w439 : Nat := 18446740762289765628
def w440 : Nat := 278159262022908
def w441 : Nat := 12587190073825341102
def w442 : Nat := 11719107999768421026
def w443 : Nat := 3377751260921868
def w444 : Nat := 18446475848706886668
def w445 : Nat := 13245679143948
def w446 : Nat := 18446744069616700428
def w447 : Nat := 17578661995559780352
def w448 : Nat := 13455272147882261178
def w449 : Nat := 18388477864458649392
def w450 : Nat := 18446515585744318512
def w451 : Nat := 1084258154755919628
def w452 : Nat := 18446743854666219468
def w453 : Nat := 281251638476748
def w454 : Nat := 17307597460963651632
def w455 : Nat := 876173328588
def w456 : Nat := 18389041707765399552
def w457 : Nat := 17216886076613765802
def w458 : Nat := 2459715994191571626
def w459 : Nat := 18229710309516177648
def w460 : Nat := 18432387754677305088
def w461 : Nat := 6148895926524396612
def w462 : Nat := 1085099281151364108
def w463 : Nat := 71776995251257548
def w464 : Nat := 12297679264776069666
def w465 : Nat := 17361654726817545468
def w466 : Nat := 13527593556008217258
def w467 : Nat := 17578658688232845552
def w468 : Nat := 12320347724212513530
def w469 : Nat := 12252792698994076170
def w470 : Nat := 14770906264011328764
def w471 : Nat := 14703351238792891404
def w472 : Nat := 18084954904991541930
def w473 : Nat := 723578337436019370
def w474 : Nat := 18229670572478745804
def w475 : Nat := 868294004923223244
def w476 : Nat := 12297917687000660730
def w477 : Nat := 12297652773417781770
def w478 : Nat := 14757448241684217084
def w479 : Nat := 14757183328101338124
def w480 : Nat := 12659524727630441130
def w481 : Nat := 13889326430589865164
def w482 : Nat := 12297828652328593920
def w483 : Nat := 6148914326164296960
def w484 : Nat := 14757394382794312704
def w485 : Nat := 3689348595698578176
def w486 : Nat := 12321754755499010730
def w487 : Nat := 12249978636421081770
def w488 : Nat := 14771750482783227084
def w489 : Nat := 14699974363705298124

def s0_T : Nat := 16782920098433788136
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64,128]
def s0_QM : List Nat := [1,2,4,16]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 16909022812174871208
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[2],[1,2],[],[1,2,1],[1],[2,1]],[3,5,7,9,11,13,14,15],[0,1,2,4,6,8,10,12])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32,128,512,2048,8192,16384,32768]
def s1_QM : List Nat := [1,2,4,16,64,256,1024,4096]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[18,14,17,5,13,0,8,22,30,3,37,15,9,28,29,2],[31,35,36,16,38,19,6,4,20,27,11,12,34,41]]
def s1_d_3 : List (List Nat) := [[w0,w1,w2,w8],[w235,w0,w2,w5],[w0,w167,w2,w5],[w10,w0,w1,w2],[w0,w64,w58,w5],[w0,w1,w2,w168],[w0,w236,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 7 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w9,w0,w1,w2,w5],[w0,w1,w7,w2,w5],[w38,w0,w1,w2,w5],[w11,w0,w1,w2,w5],[w0,w64,w1,w2,w5],[w0,w1,w2,w58,w5],[w24,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 7) (nx := s1_x_3) (decHints s1_P 12 [73667993694565]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 7 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 7) (nx := s1_x_4) (decHints s1_P 24 [7735859502437740721,12955532018260347771,3031186783933]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 16909020613151615144
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,5,14,25,29,30],[1,2,6,9,17,22,26,28])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32,16384,33554432,536870912,1073741824]
def s2_QM : List Nat := [2,4,64,512,131072,4194304,67108864,268435456]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 255 6 8 256 1103823438081 281474976710655 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_6 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [126944]) s2_cfg (LevelN_nil true s2_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 18368774315436605162
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,3,5,6,7,9,10,11,12,13,14,15],[0,2,4,8])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s3_QM : List Nat := [1,4,16,256]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 15 12 4 16 18764998447377 281474976710655 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [992]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 12297264087467337864
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,7,11,13,19,21,25,29],[1,2,5,9,17,28])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,128,2048,8192,524288,2097152,33554432,536870912]
def s4_QM : List Nat := [2,4,32,512,131072,268435456]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 8 6 64 4467856773185 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [3040]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 17215272259831787240
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[3,5,6,7,9,10,11,13,14,15],[0,1,2,4,8,12])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768]
def s5_QM : List Nat := [1,2,4,16,256,4096]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [736]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 17216961109692444392
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,5,6,9,10,17,18],[1,2,4,8,16])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,512,1024,131072,262144]
def s6_QM : List Nat := [2,4,16,256,65536]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 7 5 32 1108378657 34359738367 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [3296]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 16927037485566454504
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s7_QM : List Nat := [1,2,4,16,256,1024,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [992]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 12144141665741351040
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[7,11,13,19,29],[3,5,6,9,10,12,17,18,21,25])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [128,2048,8192,524288,536870912]
def s8_QM : List Nat := [8,32,64,512,1024,4096,131072,262144,2097152,33554432]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 5 10 1024 1100586419201 1125899906842623 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [3040]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 17215830811738827496
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false),(281470681808895,5,[0,1,2,3],false),(71777214294589695,5,[0,1,2,4],false),(1095216660735,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1),(1,4,3)]),(1,[]),(2,[]),(0,[(0,0,1),(1,4,2)]),(0,[(0,0,1),(3,4,2)]),(3,[]),(0,[(1,0,1),(2,4,2)]),(0,[(1,0,1),(0,4,2)]),(0,[(1,0,1),(2,4,3)]),(0,[(1,0,2),(2,4,3)]),(0,[(2,1,2),(1,4,3)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(2,0,3)]),(0,[(1,1,2)]),(0,[(2,1,3)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[3]],[3,5,6,9,11,13,14,17,19,21,22,25,26],[0,1,2,8,10,12,18,20,24])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32,64,512,2048,8192,16384,131072,524288,2097152,4194304,33554432,67108864]
def s9_QM : List Nat := [1,2,4,256,1024,4096,262144,1048576,16777216]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 20 20 511 13 9 512 (ofL [18049651735527937,282025808367624]) (ofL [1152921504606846975,144115188075855871]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,3,6,15,12,13,20,21,14,9,1,31,32,22,27],[34,38,24,23,25,26,30,35,16,17,18,19,29,4,37,41],[43,44,45,10,48,50,47,11,33,54,55,56,59,28,60,70],[39,72,71,40,7,42,79,36,89,93,49,96,97,58,107,61],[65,5,63,68,69,8,78,81,51,73,74,80,85,86,87,83],[84,88,46,92,95,94,52,53,103,62,109,64,111]]
def s9_d_3 : List (List Nat) := [[w0,w1,w65,w59],[w60,w73,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w17,w1,w18,w5,w3],[w11,w0,w18,w5,w3],[w11,w0,w2,w5,w19],[w0,w1,w18,w5,w19],[w39,w0,w1,w18,w3],[w0,w7,w18,w5,w3],[w1,w7,w18,w5,w3],[w0,w1,w18,w5,w59],[w237,w0,w1,w18,w3],[w0,w1,w2,w8,w19],[w39,w0,w1,w2,w19],[w0,w7,w2,w5,w19],[w0,w1,w169,w5,w3],[w0,w1,w2,w5,w170],[w45,w0,w2,w5,w3],[w45,w1,w2,w5,w3],[w0,w7,w2,w5,w74],[w20,w0,w1,w40,w3],[w21,w20,w0,w1,w5],[w238,w20,w0,w1,w3],[w60,w20,w0,w1,w5],[w21,w0,w1,w40,w2],[w171,w0,w1,w5,w3],[w172,w0,w1,w2,w5],[w21,w10,w0,w1,w2],[w239,w0,w1,w2,w5],[w0,w1,w2,w5,w240],[w11,w0,w2,w5,w74],[w241,w0,w1,w5,w3],[w173,w0,w1,w2,w5],[w0,w1,w174,w5,w3],[w0,w1,w2,w5,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 2 [135]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 32 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w17,w9,w1,w2,w5,w3],[w11,w9,w0,w2,w5,w3],[w9,w0,w1,w18,w5,w3],[w0,w1,w18,w5,w3],[w9,w0,w1,w2,w5,w19],[w0,w1,w2,w5,w8,w3],[w0,w1,w2,w5,w19],[w176,w0,w1,w2,w5,w3],[w39,w9,w0,w1,w2,w3],[w9,w0,w7,w2,w5,w3],[w9,w1,w7,w2,w5,w3],[w17,w0,w7,w2,w5,w3],[w11,w1,w7,w2,w5,w3],[w0,w7,w2,w5,w27,w3],[w41,w0,w7,w2,w5,w3],[w20,w0,w1,w7,w5,w3],[w20,w0,w1,w5,w3],[w0,w1,w40,w7,w2,w3],[w0,w1,w2,w5,w83,w3],[w21,w0,w1,w7,w2,w5],[w21,w0,w1,w2,w5,w3],[w21,w0,w1,w2,w5],[w0,w1,w2,w5,w84,w3],[w177,w0,w1,w2,w5,w3],[w17,w11,w0,w2,w5,w3],[w17,w11,w1,w2,w5,w3],[w0,w1,w2,w5,w75,w3],[w178,w0,w1,w2,w5,w3],[w11,w0,w2,w5,w27,w3],[w41,w11,w0,w2,w5,w3],[w47,w0,w1,w2,w5,w50],[w0,w1,w2,w5,w50,w51],[w0,w76,w1,w2,w5,w3],[w85,w0,w1,w2,w5,w3],[w86,w0,w1,w2,w5,w28],[w86,w0,w1,w2,w5],[w0,w1,w112,w2,w5,w3],[w0,w87,w1,w2,w5,w3],[w47,w41,w0,w1,w2,w5],[w77,w0,w1,w2,w5,w3],[w88,w0,w1,w2,w5,w3],[w41,w0,w1,w2,w5,w51],[w0,w179,w1,w2,w5,w3],[w89,w0,w1,w2,w5,w3],[w41,w0,w1,w2,w139,w3],[w0,w1,w2,w5,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 32) (nx := s9_x_4) (decHints s9_P 119 [13240513116551020656,15326543209597350104,4259028322865427379,12880490994976103947,1977354795215446263,5565324892850662347,18003376828124150031,1567707511736450208,13094146778994099898,1351276910123069692,2570078685600353932,14781553062802800812,54974991548]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 46 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w9,w0,w1,w2,w5,w3],[w0,w1,w7,w2,w5,w3],[w17,w0,w1,w2,w5,w3],[w11,w0,w1,w2,w5,w3],[w0,w1,w2,w5,w28,w3],[w47,w0,w1,w2,w5,w3],[w0,w1,w2,w5,w27,w3],[w41,w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 46) (nx := s9_x_5) (decHints s9_P 250 [15132263572722182231,15542241369475439028,9780441879147756215,4912128334075380201,314052415282495925,2263940878992460608,5904522710425215473,295996356723248477,1568975686074179669,685720590027768247,13583403134606057574,17951238603710147457,17447508946337594785,3295544131902894608,3616407147465346480,13894925441149354769,12403812837618668021,2212370368684993553,15954878132723178545,18087295177508987453,1382941746383536048,13889120981819989835,1090490216256565760,1243258620955417364,319865612]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 8 = s9_d_6.length := rfl
def s9_d_7 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 8) (nx := s9_x_6) (decHints s9_P 30 [1359096572990405511,12766784317858880299,1250538034357]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 16755898088346413192
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,128,2048,8192,16384,32768]
def s10_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [736]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 16764905425042204840
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s11_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [992]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 16927037073249593992
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false),(71777214294589695,5,[0,1,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(281470681808895,5,[0,1,3,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[9,13,14,15,19,21,22,25],[5,6,10,12,17,18])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [512,8192,16384,32768,524288,2097152,4194304,33554432]
def s12_QM : List Nat := [32,64,1024,4096,131072,262144]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 63 8 6 64 4467856773185 281474976710655 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,3,4,5,2,6,7]]
def s12_d_4 : List (List Nat) := [[w29,w0,w1,w5,w3],[w0,w1,w2,w8,w3],[w0,w1,w30,w5,w3],[w10,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 4 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w9,w0,w1,w2,w5,w3],[w0,w1,w7,w2,w5,w3],[w17,w0,w1,w2,w5,w3],[w11,w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 4) (nx := s12_x_4) (decHints s12_P 12 [90645387875376]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 4 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 4) (nx := s12_x_5) (decHints s12_P 20 [2162257914891368003,68272265241057]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 12141889865927141504
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[7,11,13,15],[0,1,2,3,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [128,2048,8192,32768]
def s13_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [992]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 17215265387884112040
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(4919131752989213764,4,[2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(71777214294589695,5,[0,1,2,4],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,5,[0,1,2,3],false),(18446462603027742720,5,[0,1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,7,13,14,19,21,22,25,26],[1,6,9,10,12,17,18,20,24])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,128,8192,16384,524288,2097152,4194304,33554432,67108864]
def s14_QM : List Nat := [2,64,512,1024,4096,131072,262144,1048576,16777216]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 8 8 511 9 9 512 (ofL [18049651735527937,4104]) (ofL [1152921504606846975,2097151]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,3,1,4,5,2,6,7,8,9]]
def s14_d_6 : List (List Nat) := [[w0,w1,w2,w52,w5,w3],[w53,w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 46 [4827881981102530560,4832663689178347060,4805219366434356]) s14_cfg (LevelN_nil true s14_T 5) rfl rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 2 = s14_d_6.length := rfl
def s14_d_7 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 2) (nx := s14_x_6) (decHints s14_P 40 [6949107277013995536,3621482433952815378,1128489586]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 16927034874226337928
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s15_B s7_B s7_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(2459565876494606882,4,[2,3,4],false),(71777214294589695,5,[0,1,2,4],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,5,[0,1,2,3],false),(18446462603027742720,5,[0,1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,7,11,13,14,19,21,22,25],[1,5,6,9,10,12,17,18,24])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,128,2048,8192,16384,524288,2097152,4194304,33554432]
def s15_QM : List Nat := [2,32,64,512,1024,4096,131072,262144,16777216]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 8 8 511 9 9 512 (ofL [18049651735527937,4104]) (ofL [1152921504606846975,2097151]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,2,0,4,5,3,6,7,8,9]]
def s15_d_6 : List (List Nat) := [[w66,w0,w1,w2,w5,w3],[w63,w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 46 [7455203695527284994,4832664010038247936,4821712040850996]) s15_cfg (LevelN_nil true s15_T 5) rfl rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 2 = s15_d_6.length := rfl
def s15_d_7 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 2) (nx := s15_x_6) (decHints s15_P 40 [506096419091252481,2604032148335857953,1128474406]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 17215835209785339624
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[3,5,6,9,10,17,22,26],[1,2,4,8,16,18,24])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,64,512,1024,131072,4194304,67108864]
def s16_QM : List Nat := [2,4,16,256,65536,262144,16777216]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 127 8 7 128 567382630219905 72057594037927935 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2784]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 18446461426206703342
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,2,5,6,9,10,12,17,18,20,24],[0,4,8,16])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,32,64,512,1024,4096,131072,262144,1048576,16777216]
def s17_QM : List Nat := [1,16,256,65536]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 15 11 4 16 1172812402961 17592186044415 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [3808]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 18369900215343709930
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,3,6,9,10,12,18,21,28],[0,2,4,8,16,20,24])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,64,512,1024,4096,262144,2097152,268435456]
def s18_QM : List Nat := [1,4,16,256,65536,1048576,16777216]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [3040]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 17215830811738696328
def s19_R : List Nat := [0,1,2,3,4,5]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,5,21),(5,5,37)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (9570295239278626,4,[2,4,5],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (1085102592571150095,7,[0,1,3,4,5],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (3689348814741910323,6,[0,3,2,4,5],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (17361641481138401520,6,[0,1,3,4,5],false) := mkSlice (w := 4) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (6148914691236517205,6,[1,2,3,4,5],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (1085102592318504960,6,[0,1,3,4],false) := mkSlice (w := 32) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (18446744069414584320,8,[0,1,2,3,4],false) := mkSlice (w := 32) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (1030792151280,4,[0,1,5],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (15728880,4,[0,1,4],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (281470681808895,7,[0,1,2,3,5],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (4294967295,8,[0,1,3,2,4],false) := mkSlice (w := 0) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (1095216660480,4,[0,1,2],false) := mkSlice (w := 32) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_13 : SliceProp true s19_R s19_T (71777214294589695,8,[0,1,2,4,5],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_14 : SliceProp true s19_R s19_T (252641280,4,[0,1,3],false) := mkSlice (w := 16) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_15 : SliceProp true s19_R s19_T (16711680,4,[0,1,2],false) := mkSlice (w := 16) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_16 : SliceProp true s19_R s19_T (18446462603027742720,6,[0,1,2,3,5],false) := mkSlice (w := 16) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_17 : SliceProp true s19_R s19_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_18 : SliceProp true s19_R s19_T (12297829382473034410,6,[1,3,2,4,5],false) := mkSlice (w := 1) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_19 : SliceProp true s19_R s19_T (14757395258967641292,6,[0,2,3,4,5],false) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(9570295239278626,4,[2,4,5],false),(1085102592571150095,7,[0,1,3,4,5],false),(1145324612,4,[2,3,4],false),(3689348814741910323,6,[0,3,2,4,5],false),(17361641481138401520,6,[0,1,3,4,5],false),(6148914691236517205,6,[1,2,3,4,5],false),(1085102592318504960,6,[0,1,3,4],false),(18446744069414584320,8,[0,1,2,3,4],false),(1030792151280,4,[0,1,5],false),(15728880,4,[0,1,4],false),(281470681808895,7,[0,1,2,3,5],false),(4294967295,8,[0,1,3,2,4],false),(1095216660480,4,[0,1,2],false),(71777214294589695,8,[0,1,2,4,5],false),(252641280,4,[0,1,3],false),(16711680,4,[0,1,2],false),(18446462603027742720,6,[0,1,2,3,5],false),(61680,4,[0,1,3],false),(12297829382473034410,6,[1,3,2,4,5],false),(14757395258967641292,6,[0,2,3,4,5],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_19
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(0,0,1)]),(7,[(0,0,1),(1,5,3)]),(6,[(0,0,1),(1,4,3)]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(10,[(0,0,1),(3,5,2)]),(12,[]),(6,[(0,0,1),(1,4,2)]),(6,[(0,0,1),(3,4,2)]),(6,[]),(6,[(0,0,1),(3,4,3)]),(10,[(0,0,1),(1,5,3)]),(13,[]),(1,[(0,0,1),(1,5,2)]),(14,[]),(1,[(0,0,1),(3,5,2)]),(15,[]),(16,[]),(1,[(0,0,1),(3,5,3)]),(17,[]),(18,[]),(6,[(1,0,1)]),(7,[(1,0,1),(2,5,3)]),(6,[(1,0,1),(0,4,2)]),(6,[(1,0,1),(2,4,2)]),(6,[(1,0,1),(0,4,3)]),(6,[(1,0,1),(2,4,3)]),(10,[(1,0,1),(0,5,2)]),(1,[(1,0,1),(0,5,2)]),(1,[(1,0,1),(2,5,2)]),(10,[(1,0,1),(2,5,3)]),(1,[(1,0,1),(0,5,3)]),(19,[]),(6,[(1,1,3)]),(6,[(2,0,3)]),(7,[(2,0,1),(0,0,1)]),(7,[(2,0,1)]),(7,[(3,0,1),(0,0,1)]),(7,[(3,0,1)]),(1,[(0,0,1)]),(10,[(0,0,1)]),(7,[(0,0,1),(1,5,2)]),(7,[(0,0,1)]),(7,[(2,0,3),(0,5,1)]),(7,[(0,0,1),(3,5,3)]),(7,[(0,0,1),(1,5,4)]),(7,[(0,0,1),(3,5,4)]),(7,[(0,0,1),(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(7,[(2,0,1),(1,0,1)]),(7,[(3,0,1),(1,0,1)]),(7,[(1,0,1),(1,1,3)]),(7,[(2,1,3),(1,0,1)]),(7,[(1,0,1)]),(1,[(1,0,1)]),(10,[(1,0,1)]),(7,[(1,0,1),(2,5,2)]),(7,[(1,0,1),(0,5,3)]),(7,[(1,0,1),(1,5,3)]),(7,[(1,0,1),(0,5,4)]),(7,[(1,0,1),(2,5,4)]),(7,[(2,0,1),(1,5,3)]),(7,[(2,0,3),(2,5,1)]),(7,[(2,0,1),(3,0,1)]),(6,[(2,0,1)]),(10,[(2,0,1)]),(7,[(3,0,1),(1,5,3)]),(7,[(1,0,3),(3,5,1)]),(7,[(3,0,1),(1,1,3)]),(7,[(2,1,3),(3,0,1)]),(6,[(3,0,1)]),(10,[(3,0,1)]),(1,[(2,1,2)]),(7,[(2,0,3),(1,0,3)]),(7,[(1,0,3),(1,1,3)]),(7,[(1,0,3),(0,5,1)]),(7,[(1,0,3),(2,5,1)]),(7,[(1,0,3),(2,5,4)]),(7,[(2,0,3),(1,5,1)]),(7,[(2,0,3),(3,5,1)]),(7,[(2,0,3),(2,1,3)]),(1,[(1,0,2)]),(7,[(1,1,3),(0,5,0)]),(7,[(1,1,3),(2,5,0)]),(7,[(2,1,3),(1,1,3)]),(7,[(2,1,3),(1,5,0)]),(7,[(2,1,3),(3,5,0)]),(7,[(2,1,3),(1,5,4)]),(13,[(0,0,2)]),(7,[(2,0,4)]),(7,[(1,1,4)]),(7,[(1,0,3)]),(11,[(1,0,2)]),(7,[(2,0,3)]),(13,[(3,1,2)]),(7,[(1,1,3)]),(7,[(2,1,3)]),(11,[(2,1,2)]),(7,[(1,0,4)]),(7,[(2,1,4)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,7,9,11,13,14,19,21,22,23,25,26,29,30,35,37,38,41,46,49,51,54,58,59,61,62],[0,1,2,4,5,6,10,12,17,18,20,24,33,34,36,40,42,44,48,50,52,56,60])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,128,512,2048,8192,16384,524288,2097152,4194304,8388608,33554432,67108864,536870912,1073741824,34359738368,137438953472,274877906944,2199023255552,70368744177664,562949953421312,2251799813685248,18014398509481984,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904]
def s19_QM : List Nat := [1,2,4,16,32,64,1024,4096,131072,262144,1048576,16777216,8589934592,17179869184,68719476736,1099511627776,4398046511104,17592186044416,281474976710656,1125899906842624,4503599627370496,72057594037927936,1152921504606846976]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 110 110 8388607 26 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,34359742464]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,5,29,10,2,3,18,1,41,12,4,26,21,9,13,11],[23,25,15,28,20,38,64,48,7,31,57,58,49,65,39,22],[51,63,45,47,6,30,16,33,75,81,14,36,113,27,40,110],[112,8,142,35,248,74,80,111,122,201,114,116,117,118,175,181],[399,119,120,138,145,149,347,125,130,137,143,24,166,37,197,199],[200,211,369,115,121,133,136,139,169,189,202,212,215,229,286,298],[301,302,382,403,123,131,140,141,150,158,160,163,164,178,183,191],[198,204,205,206,207,209,213,214,216,217,218,219,224,280,299,321],[335,354,356,357,370,406,442,464,98,101,102,104,106,107,126,127],[128,129,134,135,148,153,154,159,162,167,168,173,176,184,187,203],[208,222,223,225,237,246,260,262,265,281,297,300,305,311,318,337],[365,367,368,372,374,375,378,384,409,434,437,438,441,450,458,481],[486,124,17,132,144,147,151,152,156,161,170,171,174,32,177,179],[180,182,185,188,190,193,194,220,231,236,252,253,257,258,261,263],[264,268,269,277,278,282,283,289,290,291,293,303,304,310,328,330],[340,342,353,366,376,380,387,404,418,425,432,433,440,445,448,459],[468,469,470,472,479,482,483,484,487,491,496]]
def s19_d_5_0 : List (List Nat) := [[w11,w0,w2,w48,w3,w4],[w11,w0,w2,w8,w3,w67],[w25,w11,w0,w2,w8,w3],[w0,w1,w18,w48,w3,w4],[w0,w1,w18,w8,w3,w67],[w25,w0,w1,w18,w8,w3],[w0,w1,w18,w15,w19,w4],[w0,w1,w18,w5,w19,w67],[w25,w0,w1,w18,w5,w19],[w0,w1,w18,w180,w19,w4],[w0,w1,w18,w5,w19,w181],[w140,w0,w1,w18,w5,w19],[w0,w1,w2,w48,w19,w4],[w0,w1,w18,w8,w3,w182],[w140,w0,w1,w18,w8,w3],[w0,w1,w18,w141,w19,w4],[w0,w1,w18,w5,w19,w182],[w0,w1,w18,w48,w19,w4],[w0,w1,w18,w5,w19,w242],[w0,w1,w18,w141,w3,w34],[w0,w1,w2,w8,w19,w67],[w25,w0,w1,w2,w8,w19],[w0,w1,w2,w8,w19,w181],[w140,w0,w1,w2,w8,w19],[w25,w31,w0,w1,w2,w8],[w243,w31,w0,w1,w2,w8],[w0,w1,w2,w183,w8,w3],[w42,w0,w1,w2,w48,w3],[w184,w0,w1,w2,w8,w3],[w23,w0,w1,w2,w48,w3],[w0,w1,w2,w90,w8,w3],[w0,w1,w2,w8,w3,w91],[w0,w1,w2,w92,w8,w3],[w0,w7,w2,w48,w3,w4],[w0,w7,w2,w8,w3,w67],[w0,w33,w2,w8,w3,w4],[w25,w0,w7,w2,w8,w3],[w68,w0,w2,w65,w3,w113],[w0,w1,w65,w6,w121,w4],[w0,w1,w65,w3,w6,w113],[w114,w0,w1,w2,w48,w3],[w244,w0,w1,w2,w48,w3],[w0,w1,w2,w245,w8,w3],[w0,w49,w2,w8,w3,w43],[w25,w0,w49,w2,w8,w3],[w25,w55,w0,w2,w8,w3],[w0,w1,w2,w8,w3,w246],[w0,w1,w2,w247,w8,w3],[w142,w0,w1,w2,w19,w4],[w142,w42,w0,w1,w2,w3],[w45,w0,w2,w15,w3,w4],[w45,w0,w2,w5,w3,w67],[w25,w45,w0,w2,w5,w3],[w45,w1,w2,w15,w3,w4],[w45,w1,w2,w5,w3,w67],[w25,w45,w1,w2,w5,w3],[w69,w0,w1,w6,w26,w4],[w69,w0,w1,w3,w6,w13],[w37,w0,w1,w14,w26,w4],[w37,w0,w1,w14,w3,w13],[w185,w0,w1,w2,w48,w3],[w93,w0,w1,w2,w48,w3],[w25,w0,w1,w2,w186,w3],[w0,w49,w2,w5,w3,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_0 : LevelN true s19_T 5 s19_d_5_0 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
def s19_d_5_1 : List (List Nat) := [[w0,w1,w2,w5,w3,w248],[w56,w20,w0,w1,w3,w4],[w10,w20,w0,w1,w3,w67],[w25,w10,w20,w0,w1,w3],[w21,w20,w0,w1,w15,w4],[w21,w20,w0,w1,w5,w67],[w25,w21,w20,w0,w1,w5],[w21,w56,w0,w1,w2,w4],[w21,w20,w0,w1,w5,w143],[w21,w20,w0,w1,w188,w4],[w21,w20,w0,w1,w5,w189],[w10,w20,w0,w1,w3,w143],[w10,w20,w0,w1,w3,w190],[w21,w20,w0,w1,w144,w4],[w21,w20,w0,w1,w5,w190],[w35,w20,w0,w1,w144,w3],[w21,w56,w20,w0,w1,w4],[w249,w21,w20,w0,w1,w5],[w25,w10,w0,w1,w32,w2],[w250,w10,w0,w1,w32,w2],[w21,w10,w0,w1,w2,w67],[w25,w21,w10,w0,w1,w2],[w21,w10,w0,w1,w2,w143],[w21,w10,w0,w1,w2,w189],[w56,w0,w1,w44,w2,w3],[w10,w0,w1,w2,w191,w3],[w10,w192,w0,w1,w2,w3],[w56,w23,w0,w1,w2,w3],[w10,w0,w1,w2,w90,w3],[w10,w0,w1,w2,w3,w91],[w10,w0,w1,w2,w92,w3],[w122,w73,w0,w1,w6,w4],[w123,w73,w0,w1,w3,w6],[w10,w0,w1,w2,w251,w3],[w56,w115,w0,w1,w2,w3],[w10,w0,w1,w2,w252,w3],[w10,w0,w1,w2,w3,w253],[w254,w56,w0,w1,w2,w3],[w21,w0,w1,w145,w2,w4],[w0,w1,w145,w44,w2,w3],[w0,w1,w70,w6,w26,w4],[w0,w1,w70,w3,w6,w13],[w0,w1,w33,w14,w26,w4],[w0,w1,w33,w14,w3,w13],[w56,w193,w0,w1,w2,w3],[w56,w93,w0,w1,w2,w3],[w25,w0,w1,w2,w194,w3],[w255,w0,w1,w2,w5,w3],[w0,w195,w1,w2,w3,w13],[w196,w0,w1,w2,w3,w13],[w55,w0,w2,w127,w3,w4],[w0,w1,w2,w127,w3,w43],[w25,w0,w1,w2,w127,w3],[w146,w0,w1,w2,w3,w43],[w25,w146,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_1 : LevelN true s19_T 5 s19_d_5_1 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
def s19_d_5 : List (List Nat) := (s19_d_5_0 ++ s19_d_5_1)
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := (LevelN_append s19_l_5_0 s19_l_5_1)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 119 = s19_d_5.length := by decide +kernel
def s19_d_6_0 : List (List Nat) := [[w17,w1,w2,w54,w5,w3,w4],[w17,w9,w1,w2,w15,w3,w4],[w11,w0,w22,w2,w8,w3,w4],[w11,w0,w2,w8,w3,w6,w4],[w16,w11,w0,w2,w8,w3,w4],[w12,w11,w0,w2,w8,w3,w4],[w11,w0,w2,w54,w5,w3,w4],[w11,w9,w0,w2,w15,w3,w4],[w0,w1,w18,w5,w3,w78,w4],[w0,w1,w22,w18,w8,w3,w4],[w0,w1,w18,w8,w3,w6,w4],[w16,w0,w1,w18,w8,w3,w4],[w12,w0,w1,w18,w8,w3,w4],[w0,w1,w2,w8,w3,w59,w4],[w94,w0,w1,w2,w8,w3,w4],[w0,w1,w22,w18,w5,w19,w4],[w0,w1,w18,w5,w19,w6,w4],[w16,w0,w1,w18,w5,w19,w4],[w12,w0,w1,w18,w5,w19,w4],[w0,w1,w147,w18,w5,w19,w4],[w0,w1,w18,w5,w19,w59,w4],[w148,w0,w1,w18,w5,w19,w4],[w95,w0,w1,w18,w5,w19,w4],[w0,w1,w2,w54,w5,w19,w4],[w0,w1,w18,w5,w3,w6,w34],[w12,w0,w1,w18,w5,w3,w34],[w0,w1,w2,w5,w3,w59,w34],[w94,w0,w1,w2,w5,w3,w34],[w0,w1,w54,w18,w5,w3,w4],[w9,w0,w1,w18,w15,w3,w4],[w37,w0,w1,w18,w5,w3,w4],[w124,w0,w1,w18,w5,w3,w4],[w37,w0,w1,w2,w5,w3,w4],[w0,w1,w128,w18,w8,w3,w4],[w0,w1,w18,w8,w3,w59,w4],[w94,w0,w1,w18,w8,w3,w4],[w129,w0,w1,w18,w8,w3,w4],[w0,w1,w128,w18,w5,w19,w4],[w94,w0,w1,w18,w5,w19,w4],[w129,w0,w1,w18,w5,w19,w4],[w0,w1,w54,w18,w5,w19,w4],[w0,w1,w128,w18,w5,w3,w34],[w0,w1,w18,w5,w3,w59,w34],[w94,w0,w1,w18,w5,w3,w34],[w129,w0,w1,w18,w5,w3,w34],[w9,w0,w1,w18,w141,w3,w4],[w0,w1,w2,w8,w3,w78,w4],[w31,w0,w1,w2,w5,w78,w4],[w29,w0,w1,w8,w3,w6,w4],[w12,w29,w0,w1,w8,w3,w4],[w29,w39,w0,w1,w3,w6,w4],[w12,w29,w39,w0,w1,w3,w4],[w29,w0,w1,w96,w5,w3,w4],[w29,w31,w0,w1,w5,w6,w4],[w31,w37,w0,w1,w2,w5,w4],[w29,w31,w0,w1,w96,w5,w4],[w29,w37,w0,w1,w5,w3,w4],[w29,w0,w1,w8,w3,w78,w4],[w29,w39,w0,w1,w3,w78,w4],[w29,w31,w0,w1,w5,w78,w4],[w29,w149,w0,w1,w8,w3,w4],[w29,w39,w149,w0,w1,w3,w4],[w29,w31,w37,w0,w1,w5,w4],[w0,w1,w22,w2,w8,w19,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0 : LevelN true s19_T 6 s19_d_6_0 := levelStep_fast (nl := 119) (nx := s19_x_5) (decHints s19_P 163 [15514158839423108311,4703253141126922660,1080880530821814303,436586522109625665,15050204848308176655,2094935039287575878,13385543561646480400,15182682665821411236,869028651449528065,7346591382602072927,1094902242102036928,12978727700565221180,16088618706585535575,7211125979517031184,4832607898608321605,84727051784415]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1 : List (List Nat) := [[w0,w1,w2,w8,w19,w6,w4],[w16,w0,w1,w2,w8,w19,w4],[w12,w0,w1,w2,w8,w19,w4],[w95,w0,w1,w2,w8,w3,w4],[w0,w1,w147,w2,w8,w19,w4],[w0,w1,w2,w8,w19,w59,w4],[w148,w0,w1,w2,w8,w19,w4],[w95,w0,w1,w2,w8,w19,w4],[w0,w1,w2,w96,w8,w3,w4],[w31,w0,w1,w2,w8,w6,w4],[w16,w31,w0,w1,w2,w8,w4],[w31,w0,w1,w2,w96,w8,w4],[w31,w197,w0,w1,w2,w8,w4],[w0,w1,w2,w8,w3,w6,w34],[w12,w0,w1,w2,w8,w3,w34],[w42,w0,w1,w22,w2,w8,w3],[w42,w0,w1,w2,w8,w3,w6],[w16,w42,w0,w1,w2,w8,w3],[w12,w42,w0,w1,w2,w8,w3],[w0,w1,w2,w54,w8,w3,w4],[w9,w0,w1,w2,w48,w3,w4],[w37,w0,w1,w2,w8,w3,w4],[w150,w0,w1,w2,w8,w3,w4],[w124,w0,w1,w2,w8,w3,w4],[w68,w0,w2,w8,w14,w3,w4],[w0,w1,w8,w14,w3,w6,w4],[w16,w0,w1,w8,w14,w3,w4],[w0,w1,w2,w8,w3,w97,w4],[w98,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w8,w3,w99,w4],[w46,w0,w1,w8,w3,w6,w4],[w0,w1,w2,w8,w15,w3,w4],[w0,w1,w2,w5,w48,w3,w4],[w23,w0,w1,w22,w2,w8,w3],[w0,w1,w2,w8,w6,w26,w4],[w36,w0,w1,w2,w8,w6,w4],[w57,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w8,w3,w6,w13],[w23,w0,w1,w2,w8,w3,w6],[w198,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w100,w8,w3,w4],[w16,w23,w0,w1,w2,w8,w3],[w0,w1,w2,w101,w8,w3,w4],[w12,w0,w1,w2,w8,w26,w4],[w12,w0,w1,w2,w8,w3,w13],[w23,w12,w0,w1,w2,w8,w3],[w102,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w103,w8,w3,w4],[w0,w7,w22,w2,w8,w3,w4],[w0,w7,w2,w8,w3,w6,w4],[w16,w0,w7,w2,w8,w3,w4],[w12,w0,w7,w2,w8,w3,w4],[w68,w0,w2,w8,w65,w3,w4],[w0,w1,w8,w65,w3,w6,w4],[w16,w0,w1,w8,w65,w3,w4],[w0,w1,w2,w65,w3,w121,w4],[w0,w1,w2,w65,w3,w113],[w0,w1,w2,w8,w3,w256,w4],[w257,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w8,w3,w258,w4],[w199,w0,w1,w8,w3,w6,w4],[w0,w1,w2,w8,w48,w3,w4],[w0,w1,w2,w48,w3,w4],[w114,w0,w1,w22,w2,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1 : LevelN true s19_T 6 s19_d_6_1 := levelStep_fast (nl := 119) (nx := s19_x_5) (decHints s19_P 169 [5228412884139065669,17601715792035050565,12825605524514162037,1989206028859793652,14537007496084409777,368764878712070395,987655291678361179,3153078037047372215,4683796441088077627,12972571291997651163,17361641604679889587,5837387355560932504,10807443528416692879,16990409039717654683,13550685707664626752,16840301368958631215,3711180572523456]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_2 : List (List Nat) := [[w0,w49,w2,w8,w3,w6,w4],[w55,w0,w2,w8,w3,w6,w4],[w0,w1,w2,w8,w6,w121,w4],[w200,w0,w1,w2,w8,w6,w4],[w198,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w8,w3,w6,w113],[w114,w0,w1,w2,w8,w3,w6],[w0,w1,w2,w8,w3,w43,w6],[w25,w0,w1,w2,w8,w3,w6],[w0,w1,w2,w8,w259,w3,w4],[w0,w1,w2,w8,w3,w6,w4],[w16,w114,w0,w1,w2,w8,w3],[w0,w1,w2,w8,w260,w3,w4],[w12,w0,w1,w2,w8,w121,w4],[w12,w0,w1,w2,w8,w3,w113],[w114,w12,w0,w1,w2,w8,w3],[w261,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w262,w8,w3,w4],[w0,w1,w2,w263,w5,w3,w4],[w116,w0,w1,w2,w15,w3,w4],[w0,w1,w2,w5,w264,w3,w4],[w9,w0,w1,w2,w265,w3,w4],[w39,w0,w1,w2,w54,w3,w4],[w39,w37,w0,w1,w2,w3,w4],[w39,w124,w0,w1,w2,w3,w4],[w0,w1,w2,w96,w5,w19,w4],[w0,w1,w2,w5,w19,w6,w34],[w12,w0,w1,w2,w5,w19,w34],[w95,w0,w1,w2,w5,w3,w34],[w9,w0,w1,w2,w15,w19,w4],[w37,w0,w1,w2,w5,w19,w4],[w150,w0,w1,w2,w5,w19,w4],[w0,w1,w2,w5,w19,w59,w34],[w95,w0,w1,w2,w5,w19,w34],[w9,w0,w1,w2,w180,w19,w4],[w0,w1,w2,w14,w19,w13],[w37,w0,w1,w2,w5,w3,w34],[w124,w0,w1,w2,w5,w3,w34],[w9,w0,w1,w2,w183,w5,w3],[w42,w0,w1,w2,w54,w5,w3],[w42,w9,w0,w1,w2,w15,w3],[w184,w9,w0,w1,w2,w5,w3],[w37,w42,w0,w1,w2,w5,w3],[w45,w0,w22,w2,w5,w3,w4],[w45,w0,w2,w5,w3,w6,w4],[w16,w45,w0,w2,w5,w3,w4],[w12,w45,w0,w2,w5,w3,w4],[w0,w7,w2,w54,w5,w3,w4],[w9,w0,w7,w2,w15,w3,w4],[w9,w0,w33,w2,w5,w3,w4],[w45,w1,w22,w2,w5,w3,w4],[w45,w1,w2,w5,w3,w6,w4],[w16,w45,w1,w2,w5,w3,w4],[w12,w45,w1,w2,w5,w3,w4],[w1,w7,w2,w54,w5,w3,w4],[w9,w1,w7,w2,w15,w3,w4],[w69,w0,w1,w2,w14,w3,w13],[w69,w0,w1,w5,w3,w6,w4],[w16,w69,w0,w1,w5,w3,w4],[w69,w0,w1,w2,w3,w26,w4],[w69,w0,w1,w2,w3,w13],[w68,w9,w0,w2,w14,w3,w13],[w37,w0,w1,w5,w14,w3,w4],[w9,w0,w1,w14,w6,w26,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_2 : LevelN true s19_T 6 s19_d_6_2 := levelStep_fast (nl := 119) (nx := s19_x_5) (decHints s19_P 204 [17345910782950352372,13659313164900368533,5599282704346570573,5599176913589238623,11201361754367570395,2248056773119743415,1277250670418409904,15280908251031488433,18290719040489153622,10479112244077976034,16010258584863953989,4930050002132514514,10028209373323148054,1086408441518668575,6612970969773072654,13022175207319358347,16785182928424646837,1148698486351159108,17699392019051316217,8718510459281585667,17429005440706941427,15131917740298178533,339937504439505395]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_3 : List (List Nat) := [[w9,w0,w1,w14,w3,w6,w13],[w266,w0,w1,w2,w5,w3,w4],[w267,w0,w1,w2,w5,w3,w4],[w46,w37,w0,w1,w5,w3,w4],[w0,w1,w2,w54,w48,w3,w4],[w268,w0,w1,w2,w5,w3,w4],[w269,w0,w1,w2,w54,w3,w4],[w185,w0,w1,w2,w54,w5,w3],[w23,w0,w1,w2,w54,w5,w3],[w23,w9,w0,w1,w2,w15,w3],[w0,w1,w2,w15,w48,w3,w4],[w270,w0,w1,w2,w15,w3,w4],[w142,w9,w0,w1,w2,w3,w4],[w93,w9,w0,w1,w2,w15,w3],[w9,w0,w1,w2,w90,w5,w3],[w0,w1,w2,w186,w3,w6,w4],[w25,w201,w0,w1,w2,w5,w3],[w37,w0,w1,w2,w5,w3,w43],[w25,w37,w0,w1,w2,w5,w3],[w0,w1,w2,w5,w271,w3,w4],[w272,w37,w0,w1,w2,w5,w3],[w273,w37,w0,w1,w2,w5,w3],[w37,w0,w1,w2,w5,w26,w4],[w36,w37,w0,w1,w2,w5,w4],[w37,w0,w1,w2,w5,w3,w13],[w23,w37,w0,w1,w2,w5,w3],[w9,w0,w49,w2,w5,w3,w43],[w25,w9,w0,w49,w2,w5,w3],[w25,w55,w9,w0,w2,w5,w3],[w9,w0,w1,w2,w5,w3,w91],[w9,w0,w1,w2,w92,w5,w3],[w0,w1,w2,w5,w3,w6,w187],[w274,w0,w1,w2,w5,w3,w4],[w17,w0,w7,w2,w15,w3,w4],[w17,w0,w33,w2,w5,w3,w4],[w11,w1,w7,w2,w15,w3,w4],[w0,w7,w2,w27,w15,w3,w4],[w0,w33,w2,w5,w27,w3,w4],[w57,w0,w7,w2,w27,w3,w4],[w0,w7,w2,w104,w5,w3,w4],[w24,w0,w7,w2,w15,w3,w4],[w24,w0,w33,w2,w5,w3,w4],[w20,w0,w1,w5,w3,w79,w4],[w10,w0,w1,w2,w3,w79,w4],[w0,w1,w32,w2,w5,w79,w4],[w0,w1,w33,w2,w5,w3,w4],[w0,w1,w30,w40,w3,w6,w4],[w12,w0,w1,w30,w40,w3,w4],[w10,w0,w1,w30,w3,w6,w4],[w10,w12,w0,w1,w30,w3,w4],[w0,w1,w30,w105,w5,w3,w4],[w0,w1,w30,w32,w5,w6,w4],[w0,w1,w32,w33,w2,w5,w4],[w0,w1,w30,w32,w105,w5,w4],[w0,w1,w30,w33,w5,w3,w4],[w0,w1,w30,w40,w3,w79,w4],[w10,w0,w1,w30,w3,w79,w4],[w0,w1,w30,w32,w5,w79,w4],[w151,w0,w1,w30,w40,w3,w4],[w10,w151,w0,w1,w30,w3,w4],[w0,w1,w30,w32,w33,w5,w4],[w10,w0,w1,w2,w3,w106,w4],[w35,w0,w1,w2,w5,w3,w106],[w60,w10,w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_3 : LevelN true s19_T 6 s19_d_6_3 := levelStep_fast (nl := 119) (nx := s19_x_5) (decHints s19_P 208 [8091681136274302451,5484587456071448859,12797857468308512027,10323011996912038834,12689949612580750527,11510133793821701303,11190153541303094112,13239561987491299827,10050736075695584820,13023461103216835375,12949084108839843490,4806101361443975858,3119594820255572916,502819450944470303,10439243540232907339,12799007712196571323,8013508463496485684,2536502042704393792,12950513819241949892,2368689181728874306,17610237967505798178,2368684637972907049,5157410]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_4 : List (List Nat) := [[w35,w60,w0,w1,w2,w5,w3],[w10,w20,w0,w1,w22,w3,w4],[w10,w20,w0,w1,w3,w6,w4],[w16,w10,w20,w0,w1,w3,w4],[w10,w20,w12,w0,w1,w3,w4],[w21,w20,w0,w1,w22,w5,w4],[w21,w20,w0,w1,w5,w6,w4],[w21,w16,w20,w0,w1,w5,w4],[w21,w20,w12,w0,w1,w5,w4],[w21,w61,w0,w1,w2,w5,w4],[w152,w21,w20,w0,w1,w5,w4],[w21,w20,w0,w1,w107,w5,w4],[w60,w21,w20,w0,w1,w5,w4],[w21,w20,w0,w1,w153,w5,w4],[w35,w20,w0,w1,w5,w3,w6],[w35,w20,w12,w0,w1,w5,w3],[w20,w61,w0,w1,w5,w3,w4],[w20,w0,w1,w7,w15,w3,w4],[w20,w0,w1,w33,w5,w3,w4],[w20,w0,w1,w125,w5,w3,w4],[w10,w130,w20,w0,w1,w3,w4],[w21,w130,w20,w0,w1,w5,w4],[w35,w130,w20,w0,w1,w5,w3],[w10,w20,w0,w1,w3,w106,w4],[w21,w20,w0,w1,w5,w106,w4],[w35,w20,w0,w1,w5,w3,w106],[w60,w10,w20,w0,w1,w3,w4],[w35,w60,w20,w0,w1,w5,w3],[w10,w20,w0,w1,w131,w3,w4],[w21,w20,w0,w1,w131,w5,w4],[w35,w20,w0,w1,w131,w5,w3],[w20,w0,w1,w7,w144,w3,w4],[w21,w20,w61,w0,w1,w5,w4],[w10,w0,w1,w2,w3,w6,w4],[w0,w1,w7,w2,w275,w3,w4],[w61,w0,w1,w40,w2,w3,w4],[w0,w1,w40,w33,w2,w3,w4],[w0,w1,w125,w40,w2,w3,w4],[w0,w1,w2,w83,w15,w3,w4],[w276,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w277,w3,w4],[w10,w0,w1,w2,w105,w3,w4],[w10,w0,w1,w32,w2,w6,w4],[w16,w10,w0,w1,w32,w2,w4],[w10,w0,w1,w32,w2,w105,w4],[w10,w202,w0,w1,w32,w2,w4],[w10,w0,w1,w2,w107,w3,w4],[w21,w10,w0,w1,w22,w2,w4],[w21,w10,w0,w1,w2,w6,w4],[w21,w16,w10,w0,w1,w2,w4],[w21,w10,w12,w0,w1,w2,w4],[w152,w21,w10,w0,w1,w2,w4],[w21,w10,w0,w1,w2,w107,w4],[w60,w21,w10,w0,w1,w2,w4],[w21,w10,w0,w1,w153,w2,w4],[w10,w0,w1,w44,w22,w2,w3],[w10,w0,w1,w44,w2,w3,w6],[w16,w10,w0,w1,w44,w2,w3],[w10,w12,w0,w1,w44,w2,w3],[w35,w10,w0,w1,w2,w3,w6],[w35,w10,w12,w0,w1,w2,w3],[w56,w0,w1,w7,w2,w3,w4],[w10,w61,w0,w1,w2,w3,w4],[w10,w0,w1,w33,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_4 : LevelN true s19_T 6 s19_d_6_4 := levelStep_fast (nl := 119) (nx := s19_x_5) (decHints s19_P 169 [4176002435465020084,2710958224327058418,4559506670467739682,2526240272510250755,12415056325182192324,775823784618411047,9939504802076422927,17523773387495681092,4917730265597430582,8884312589777117163,2484652357718289179,12329490509958133559,5671195986072089522,11475435916391137503,4954204934760251979,4908734410240508144,17564900199676727796,16952149033290645312,963618]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_5 : List (List Nat) := [[w10,w0,w1,w154,w2,w3,w4],[w10,w0,w1,w125,w2,w3,w4],[w10,w0,w1,w14,w3,w6,w4],[w16,w10,w0,w1,w14,w3,w4],[w10,w0,w1,w2,w3,w97,w4],[w98,w10,w0,w1,w2,w3,w4],[w10,w0,w1,w2,w3,w99,w4],[w10,w46,w0,w1,w3,w6,w4],[w56,w0,w1,w2,w5,w3,w4],[w10,w0,w1,w2,w15,w3,w4],[w10,w23,w0,w1,w22,w2,w3],[w203,w0,w1,w2,w5,w3,w4],[w10,w0,w1,w2,w6,w26,w4],[w10,w36,w0,w1,w2,w6,w4],[w10,w57,w0,w1,w2,w3,w4],[w10,w0,w1,w2,w3,w6,w13],[w10,w23,w0,w1,w2,w3,w6],[w10,w0,w1,w2,w100,w3,w4],[w16,w10,w23,w0,w1,w2,w3],[w10,w0,w1,w2,w101,w3,w4],[w10,w12,w0,w1,w2,w26,w4],[w10,w12,w0,w1,w2,w3,w13],[w10,w23,w12,w0,w1,w2,w3],[w10,w102,w0,w1,w2,w3,w4],[w10,w0,w1,w2,w103,w3,w4],[w10,w0,w1,w2,w3,w278,w4],[w204,w10,w0,w1,w3,w6,w4],[w10,w0,w1,w2,w3,w279,w4],[w280,w10,w0,w1,w2,w3,w4],[w122,w73,w0,w1,w2,w3,w4],[w123,w73,w0,w1,w2,w3],[w73,w10,w0,w1,w3,w6,w4],[w16,w73,w10,w0,w1,w3,w4],[w10,w0,w1,w2,w281,w3,w4],[w205,w10,w0,w1,w2,w6,w4],[w10,w0,w1,w2,w282,w3,w4],[w122,w10,w0,w1,w2,w6,w4],[w122,w10,w12,w0,w1,w2,w4],[w115,w10,w0,w1,w22,w2,w3],[w115,w10,w0,w1,w2,w3,w6],[w16,w115,w10,w0,w1,w2,w3],[w115,w10,w12,w0,w1,w2,w3],[w123,w10,w0,w1,w2,w3,w6],[w123,w10,w12,w0,w1,w2,w3],[w56,w10,w0,w1,w2,w3,w4],[w56,w0,w1,w2,w3,w4],[w203,w10,w0,w1,w2,w3,w4],[w10,w0,w1,w2,w3,w43,w6],[w25,w10,w0,w1,w2,w3,w6],[w283,w10,w0,w1,w2,w3,w4],[w284,w10,w0,w1,w2,w3,w4],[w21,w0,w1,w2,w105,w5,w4],[w35,w0,w1,w2,w107,w5,w3],[w35,w21,w0,w1,w2,w5,w6],[w35,w21,w12,w0,w1,w2,w5],[w21,w0,w1,w7,w2,w15,w4],[w21,w0,w1,w33,w2,w5,w4],[w21,w0,w1,w154,w2,w5,w4],[w35,w21,w0,w1,w2,w107,w5],[w35,w60,w21,w0,w1,w2,w5],[w21,w0,w1,w7,w2,w188,w4],[w21,w0,w1,w2,w14,w13],[w0,w1,w7,w2,w191,w5,w3],[w61,w0,w1,w44,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_5 : LevelN true s19_T 6 s19_d_6_5 := levelStep_fast (nl := 119) (nx := s19_x_5) (decHints s19_P 139 [13741867033331872226,5671803771279950515,12979429873498062544,13012718187609091902,14719017002768001870,4572262807888978124,17314440009598323912,9507891423482213462,14608769131157585588,15288811352559893171,17307091431292439848,10178866144808360768,15398949531231935293,6576499395494524344,13094413963077847883,9998181043]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_6 : List (List Nat) := [[w0,w1,w44,w7,w2,w15,w3],[w192,w0,w1,w7,w2,w5,w3],[w0,w1,w33,w44,w2,w5,w3],[w35,w0,w1,w33,w2,w5,w3],[w35,w0,w1,w125,w2,w5,w3],[w0,w1,w70,w2,w14,w3,w13],[w0,w1,w70,w5,w3,w6,w4],[w16,w0,w1,w70,w5,w3,w4],[w0,w1,w70,w2,w3,w26,w4],[w0,w1,w70,w2,w3,w13],[w0,w1,w33,w5,w14,w3,w4],[w0,w1,w7,w14,w6,w26,w4],[w0,w1,w7,w14,w3,w6,w13],[w0,w1,w285,w2,w5,w3,w4],[w0,w1,w286,w2,w5,w3,w4],[w46,w0,w1,w33,w5,w3,w4],[w287,w61,w0,w1,w2,w3,w4],[w0,w1,w2,w5,w288,w3,w4],[w56,w61,w0,w1,w2,w3,w4],[w193,w61,w0,w1,w2,w5,w3],[w23,w61,w0,w1,w2,w5,w3],[w23,w0,w1,w7,w2,w15,w3],[w0,w7,w2,w15,w117,w3,w4],[w118,w0,w7,w2,w15,w3,w4],[w0,w1,w145,w7,w2,w3,w4],[w0,w1,w2,w15,w289,w3,w4],[w56,w0,w1,w2,w15,w3,w4],[w93,w0,w1,w7,w2,w15,w3],[w0,w1,w7,w2,w90,w5,w3],[w0,w1,w33,w2,w5,w3,w43],[w25,w0,w1,w33,w2,w5,w3],[w0,w1,w2,w5,w290,w3,w4],[w0,w1,w291,w33,w2,w5,w3],[w292,w0,w1,w33,w2,w5,w3],[w0,w1,w33,w2,w5,w26,w4],[w36,w0,w1,w33,w2,w5,w4],[w0,w1,w33,w2,w5,w3,w13],[w23,w0,w1,w33,w2,w5,w3],[w0,w1,w2,w194,w3,w6,w4],[w25,w206,w0,w1,w2,w5,w3],[w0,w1,w7,w2,w5,w3,w91],[w0,w1,w7,w2,w92,w5,w3],[w293,w0,w1,w2,w5,w3,w6],[w0,w1,w294,w2,w5,w3,w4],[w0,w1,w2,w84,w15,w3,w4],[w295,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w296,w3,w4],[w108,w0,w1,w2,w15,w3,w4],[w108,w57,w0,w1,w2,w3,w4],[w17,w11,w0,w2,w15,w3,w4],[w17,w11,w1,w2,w15,w3,w4],[w207,w0,w1,w2,w14,w3,w13],[w17,w68,w0,w2,w14,w3,w13],[w17,w0,w1,w14,w6,w26,w4],[w17,w0,w1,w14,w3,w6,w13],[w23,w17,w0,w1,w2,w15,w3],[w0,w1,w2,w15,w297,w3,w4],[w298,w0,w1,w2,w15,w3,w4],[w93,w17,w0,w1,w2,w15,w3],[w17,w0,w1,w2,w90,w5,w3],[w25,w208,w0,w1,w2,w5,w3],[w0,w1,w155,w2,w5,w3,w43],[w25,w0,w1,w155,w2,w5,w3],[w17,w0,w49,w2,w5,w3,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_6 : LevelN true s19_T 6 s19_d_6_6 := levelStep_fast (nl := 119) (nx := s19_x_5) (decHints s19_P 217 [13094415201786443190,6596456190659900594,13125220199586474811,14119675372601864193,3022248794499691744,15272766258103447566,17704548640125311795,13342823818048353251,12874427616769782451,17586341250967122611,12949243060917357811,17092119036561267463,17307108114041091507,5432666859561778099,356688698659896518,6575008305166640563,4293960397476281158,7872019152926681899,17583877292272301232,3906376382169172937,6619462371976103667,8514999809020835763,18388099539519613755,6293704547075]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_7 : List (List Nat) := [[w25,w17,w0,w49,w2,w5,w3],[w25,w17,w55,w0,w2,w5,w3],[w17,w0,w1,w2,w5,w3,w91],[w17,w0,w1,w2,w92,w5,w3],[w0,w1,w2,w75,w15,w3,w4],[w57,w0,w1,w2,w75,w3,w4],[w0,w1,w2,w299,w5,w3,w4],[w119,w0,w1,w2,w15,w3,w4],[w0,w1,w2,w5,w300,w3,w4],[w11,w0,w2,w27,w15,w3,w4],[w57,w11,w0,w2,w27,w3,w4],[w11,w0,w2,w104,w5,w3,w4],[w24,w11,w0,w2,w15,w3,w4],[w0,w209,w1,w2,w14,w3,w13],[w11,w0,w1,w14,w6,w26,w4],[w11,w0,w1,w14,w3,w6,w13],[w23,w11,w0,w1,w2,w15,w3],[w0,w1,w2,w15,w301,w3,w4],[w302,w0,w1,w2,w15,w3,w4],[w11,w0,w2,w15,w117,w3,w4],[w118,w11,w0,w2,w15,w3,w4],[w93,w11,w0,w1,w2,w15,w3],[w11,w0,w1,w2,w90,w5,w3],[w156,w0,w1,w2,w5,w3,w43],[w25,w156,w0,w1,w2,w5,w3],[w25,w0,w210,w1,w2,w5,w3],[w11,w0,w1,w2,w5,w3,w91],[w11,w0,w1,w2,w92,w5,w3],[w0,w1,w211,w14,w3],[w212,w0,w1,w2,w3,w13],[w38,w126,w0,w1,w2,w3,w4],[w38,w0,w1,w2,w132,w3,w4],[w126,w0,w1,w2,w27,w3,w4],[w0,w1,w2,w132,w27,w3,w4],[w0,w1,w2,w303,w5,w3,w4],[w0,w76,w1,w2,w15,w3,w4],[w304,w0,w1,w2,w5,w3,w4],[w85,w0,w1,w2,w15,w3,w4],[w86,w0,w1,w2,w28,w15,w4],[w133,w126,w0,w1,w2,w3,w4],[w305,w0,w1,w2,w5,w3,w4],[w0,w1,w109,w2,w15,w3,w4],[w0,w1,w306,w2,w5,w3,w4],[w57,w0,w1,w109,w2,w3,w4],[w0,w87,w1,w2,w15,w3,w4],[w38,w0,w1,w2,w104,w3,w4],[w38,w0,w1,w2,w134,w3,w4],[w0,w1,w2,w213,w3,w13],[w157,w0,w1,w2,w14,w3,w4],[w157,w0,w1,w2,w3,w13],[w0,w195,w1,w2,w5,w3,w4],[w0,w1,w112,w2,w14,w3,w13],[w0,w1,w2,w214,w3,w13],[w0,w1,w215,w14,w3],[w0,w1,w2,w307,w5,w3,w4],[w77,w0,w1,w2,w15,w3,w4],[w308,w0,w1,w2,w5,w3,w4],[w57,w77,w0,w1,w2,w3,w4],[w88,w0,w1,w2,w15,w3,w4],[w0,w1,w2,w104,w27,w3,w4],[w0,w1,w2,w134,w27,w3,w4],[w309,w0,w1,w2,w5,w3,w4],[w0,w120,w1,w2,w15,w3,w4],[w0,w310,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_7 : LevelN true s19_T 6 s19_d_6_7 := levelStep_fast (nl := 119) (nx := s19_x_5) (decHints s19_P 129 [2163446604159365754,3472240258821667163,11169404127480053918,1986847974362921771,13094685644993301176,1976518086051469156,8409543608488362416,8013705775987505971,15997827882197975094,12876243345120035302,4293983685601620787,12334017610563429163,45332043]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_8 : List (List Nat) := [[w89,w0,w1,w2,w15,w3,w4],[w24,w0,w1,w2,w15,w74,w4],[w0,w1,w2,w104,w117,w3,w4],[w0,w1,w2,w158,w14,w3,w4],[w0,w1,w2,w158,w3,w13],[w196,w0,w1,w2,w5,w3,w4],[w135,w0,w1,w2,w14,w3,w13],[w0,w1,w2,w216,w3,w13],[w0,w1,w217,w2,w14,w3,w13],[w218,w0,w1,w2,w14,w3,w13],[w133,w0,w1,w2,w136,w3,w4],[w0,w1,w2,w136,w117,w3,w4],[w0,w311,w1,w2,w15,w3,w4],[w312,w0,w1,w2,w15,w3,w4],[w86,w0,w1,w2,w15,w136,w4],[w0,w1,w313,w2,w15,w3,w4],[w0,w314,w1,w2,w15,w3,w4],[w133,w118,w0,w1,w2,w3,w4],[w315,w0,w1,w2,w15,w3,w4],[w316,w0,w1,w2,w15,w3,w4],[w118,w0,w1,w2,w117,w3,w4],[w0,w317,w1,w2,w15,w3,w4],[w318,w0,w1,w2,w15,w3,w4],[w118,w0,w1,w2,w15,w74,w4],[w0,w49,w159,w2,w5,w3,w4],[w25,w0,w1,w159,w2,w5,w3],[w25,w219,w0,w1,w2,w5,w3],[w110,w1,w137,w2,w5,w3,w4],[w0,w1,w2,w220,w3,w13],[w25,w0,w1,w221,w2,w5,w3],[w0,w1,w2,w127,w3,w6,w4],[w55,w138,w0,w2,w5,w3,w4],[w138,w0,w1,w2,w5,w3,w43],[w25,w138,w0,w1,w2,w5,w3],[w111,w160,w1,w2,w5,w3,w4],[w146,w0,w1,w2,w3,w6,w4],[w0,w1,w137,w2,w5,w3,w43],[w25,w0,w1,w137,w2,w5,w3],[w25,w222,w0,w1,w2,w5,w3],[w25,w0,w223,w1,w2,w5,w3],[w25,w160,w0,w1,w2,w5,w3],[w0,w1,w2,w224,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_8 : LevelN true s19_T 6 s19_d_6_8 := levelStep_fast (nl := 119) (nx := s19_x_5) (decHints s19_P 118 [12948746131252648851,123532841293412083,21193317265027099,8740195748203069446,11201361252823308979,3139964118309235035,8004292072489301579,17597938007681142264,3666175711703179789,16084224404925320691,7656888066341815264,3690184548539043315,15163]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6 : List (List Nat) := (((s19_d_6_0 ++ s19_d_6_1) ++ (s19_d_6_2 ++ s19_d_6_3)) ++ ((s19_d_6_4 ++ s19_d_6_5) ++ (s19_d_6_6 ++ (s19_d_6_7 ++ s19_d_6_8))))
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := (LevelN_append (LevelN_append (LevelN_append s19_l_6_0 s19_l_6_1) (LevelN_append s19_l_6_2 s19_l_6_3)) (LevelN_append (LevelN_append s19_l_6_4 s19_l_6_5) (LevelN_append s19_l_6_6 (LevelN_append s19_l_6_7 s19_l_6_8))))
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 554 = s19_d_6.length := by decide +kernel
def s19_d_7_0 : List (List Nat) := [[w17,w9,w1,w22,w2,w5,w3,w4],[w17,w9,w1,w2,w5,w3,w6,w4],[w16,w17,w9,w1,w2,w5,w3,w4],[w12,w17,w9,w1,w2,w5,w3,w4],[w17,w0,w1,w2,w5,w3,w6,w4],[w11,w0,w2,w8,w3,w4],[w11,w9,w0,w22,w2,w5,w3,w4],[w11,w9,w0,w2,w5,w3,w6,w4],[w16,w11,w9,w0,w2,w5,w3,w4],[w12,w11,w9,w0,w2,w5,w3,w4],[w11,w0,w1,w2,w5,w3,w6,w4],[w29,w0,w1,w18,w5,w3,w4],[w0,w1,w2,w18,w8,w3,w4],[w0,w1,w2,w18,w5,w3,w19,w4],[w0,w1,w2,w18,w5,w19,w4],[w0,w1,w2,w18,w5,w3,w34],[w9,w0,w1,w22,w18,w5,w3,w4],[w9,w0,w1,w18,w5,w3,w6,w4],[w16,w9,w0,w1,w18,w5,w3,w4],[w12,w9,w0,w1,w18,w5,w3,w4],[w9,w0,w1,w2,w5,w3,w59,w4],[w94,w9,w0,w1,w2,w5,w3,w4],[w0,w1,w18,w8,w3,w4],[w39,w0,w1,w18,w3,w4],[w0,w1,w18,w5,w3,w19,w4],[w0,w1,w18,w5,w19,w4],[w31,w0,w1,w18,w5,w4],[w0,w1,w18,w5,w3,w34],[w42,w0,w1,w18,w5,w3],[w9,w0,w1,w128,w18,w5,w3,w4],[w9,w0,w1,w18,w5,w3,w59,w4],[w94,w9,w0,w1,w18,w5,w3,w4],[w129,w9,w0,w1,w18,w5,w3,w4],[w0,w1,w18,w5,w3,w13],[w23,w0,w1,w18,w5,w3],[w0,w1,w18,w5,w3,w4],[w0,w1,w2,w319,w3,w4],[w0,w1,w2,w5,w320,w4],[w9,w0,w1,w2,w5,w3,w78,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0 : LevelN true s19_T 7 s19_d_7_0 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 542 [9616524469473187031,14160726396346961396,15407343044800091415,8206822967569678289,5629744729858838543,17869577576125682727,1289469960032264833,5845183906083708417,13817571926835556625,9085185434372261301,2265581157355689445,10345605836388060633,6860666748725512630,795761287354865140,1577805873550117660,9870254107868995073,4737981121426227684,7126209071288483870,6889511245530009957,13695360669256261192,8293395275266599751,873499987127776783,1384280126996492511,16087215534348381978,5040532898482164272,4456049787528329667,4120612947093304671,1568521831851741963,1094571972831615347,1001209782458193086,2958294375638961950,136548425901408740,5863196210753298878,17969310812797294561,16434055100083212192,2165638796850565397,136410885132451119,16149400173918938238,2180270665408519745,1001209782458192864,16480353700732964638,2180275611935997441,12817418665542435808,1151850034570854884,13334583158112948031,15056546160286305776,3521608564358492915,4134085721065304850,3643658375238302303,222081577924901391,5035057593127920384,2175502365879189534,16185565309925462496,714627926873677383,11434046829978838142,17807498874015718923,9014690849678388184,24764765622]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1 : List (List Nat) := [[w29,w0,w1,w2,w8,w3,w4],[w29,w39,w0,w1,w2,w3,w4],[w29,w31,w0,w1,w2,w5,w3,w4],[w29,w31,w0,w1,w2,w5,w4],[w29,w9,w0,w1,w5,w3,w6,w4],[w12,w29,w9,w0,w1,w5,w3,w4],[w29,w9,w0,w1,w5,w3,w78,w4],[w29,w9,w149,w0,w1,w5,w3,w4],[w29,w0,w1,w8,w3,w4],[w29,w39,w0,w1,w3,w4],[w29,w0,w1,w5,w19,w4],[w29,w31,w0,w1,w5,w3,w4],[w29,w31,w0,w1,w5,w4],[w29,w42,w0,w1,w5,w3],[w36,w29,w0,w1,w5,w3,w4],[w23,w29,w0,w1,w5,w3],[w0,w1,w2,w8,w3,w19,w4],[w0,w1,w2,w8,w19,w4],[w31,w0,w1,w2,w8,w3,w4],[w31,w0,w1,w2,w8,w4],[w0,w1,w2,w8,w3,w34],[w42,w0,w1,w2,w8,w3],[w9,w0,w1,w22,w2,w8,w3,w4],[w9,w0,w1,w2,w8,w3,w6,w4],[w16,w9,w0,w1,w2,w8,w3,w4],[w12,w9,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w8,w14,w3,w4],[w46,w0,w1,w2,w8,w3,w4],[w0,w1,w22,w2,w5,w8,w3,w4],[w0,w1,w2,w5,w8,w3,w6,w4],[w16,w0,w1,w2,w5,w8,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1 : LevelN true s19_T 7 s19_d_7_1 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 648 [15634723157311377889,2162261350865476428,12682669564518870860,7723974511666769921,17430371003520664427,15500913343576616705,15417953329642183031,1439458826192406524,16437576866318915885,5900047548697935809,3450595142933798942,6584578308216976831,18185431925577598021,18329405248130276328,13119532563139877877,17942272037382538325,2184775077084901535,2184121904736289248,16149424343851470817,143938175057075729,1720408394673569951,16149435341114566046,16185477332272801201,15132041726895005255,4688775107896802349,13971360121869964390,2184775767467625983,4746827344266543584,16221477538769789214,16509652962216255057,2163387663089155585,6579764621890401719,6570195184353951744,7053875504106856928,17718706937894265054,10589301307161550598,1231140836935442252,17455703725736918549,16464599367567122249,5520122289425030673,11177463551520477664,16221477539789861695,12325782322234990161,16185462139947729376,1001211981461462593,136385603136633886,16149417766104982654,17429104624624803395,2161939886288510945,17531494074990326109,5598178837926812422,1386855745528991517,6457940811213379887,18433598639339330372,4898722802513955985,4350439315237188081,2161939887462920559,4989712431266660609,536299939567765255,18363902909324048129,364793003223849969,5114313577093726288,766984461059660620,17800960483369731647,6104229054496049027,738404485558125044,793467098130936045,4543485835101579785,14385839846783911116,79041275]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_2 : List (List Nat) := [[w12,w0,w1,w2,w5,w8,w3,w4],[w0,w1,w2,w8,w3,w26,w4],[w36,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w8,w3,w13],[w23,w0,w1,w2,w8,w3],[w0,w7,w2,w8,w3,w4],[w0,w1,w2,w8,w65,w3,w4],[w199,w0,w1,w2,w8,w3,w4],[w0,w1,w22,w2,w8,w3,w4],[w0,w1,w2,w8,w3,w6,w4],[w16,w0,w1,w2,w8,w3,w4],[w12,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w8,w3,w121,w4],[w200,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w8,w3,w113],[w114,w0,w1,w2,w8,w3],[w0,w1,w321,w5,w3,w4],[w0,w1,w2,w8,w3,w4],[w0,w1,w2,w5,w170,w4],[w116,w0,w1,w22,w2,w5,w3,w4],[w116,w0,w1,w2,w5,w3,w6,w4],[w16,w116,w0,w1,w2,w5,w3,w4],[w116,w12,w0,w1,w2,w5,w3,w4],[w39,w0,w1,w2,w19,w4],[w39,w31,w0,w1,w2,w4],[w39,w0,w1,w2,w3,w34],[w39,w42,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_2 : LevelN true s19_T 7 s19_d_7_2 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 609 [13708686079611884528,2163054453594256377,17685357581800833281,1803987004068547811,1503035976645087385,11231148411866599680,15798628663999639884,12685243470948730075,14276336052025753088,3315690426334966779,3098509829092596539,10660319248217453024,1518027536076042287,8572161033748930817,136372435322073423,16070256364374524190,4471493889114522336,18140501701210464479,10236116390025129485,5766032495703078043,11190492956969683968,1004307960526912948,5769135133391080622,18149752355196351572,13381491482857020393,18140756261644906733,16203758014251364246,4471499377041757278,17359605017090908383,16072677475840102157,14178722368495416048,8060111133156821956,11192646908966190522,5320088494613065883,14186585104288373723,11461093470467574196,1004476007362924545,17643937074848504751,1007034770191294342,16184736441310354367,17303656946041098257,5537726373585424141,2164455275695632607,11191450640315170228,12970377598910591199,12725799316852067773,13546835242015981065,16149587180514439391,4629733702398565187,17649852779047411742,5778084365916413709,359744693301013214,16472844301833735653,1001209782404939265,4468099359969250078,11203391268354203147,4913672391790127371,5432096627186441594,5510742620156851269,13382350728522852619,16266440987672622736,16221409385156157021,2175772012409003601,5900030272385978852,4748968729010495518,16239419389908344926,16480330878567063121,1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_3 : List (List Nat) := [[w39,w9,w0,w1,w22,w2,w3,w4],[w39,w9,w0,w1,w2,w3,w6,w4],[w16,w39,w9,w0,w1,w2,w3,w4],[w12,w39,w9,w0,w1,w2,w3,w4],[w31,w0,w1,w2,w5,w19,w4],[w0,w1,w2,w5,w3,w19,w34],[w9,w0,w1,w22,w2,w5,w19,w4],[w9,w0,w1,w2,w5,w19,w6,w4],[w16,w9,w0,w1,w2,w5,w19,w4],[w12,w9,w0,w1,w2,w5,w19,w4],[w95,w9,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w19,w34],[w42,w0,w1,w2,w5,w19],[w9,w0,w1,w147,w2,w5,w19,w4],[w9,w0,w1,w2,w5,w19,w59,w4],[w148,w9,w0,w1,w2,w5,w19,w4],[w95,w9,w0,w1,w2,w5,w19,w4],[w0,w1,w2,w5,w14,w19,w4],[w0,w1,w2,w5,w19,w13],[w23,w0,w1,w2,w5,w19],[w0,w1,w169,w5,w3,w4],[w0,w1,w2,w322,w3,w4],[w0,w1,w2,w5,w19,w4],[w9,w0,w1,w2,w96,w5,w3,w4],[w31,w9,w0,w1,w2,w5,w6,w4],[w16,w31,w9,w0,w1,w2,w5,w4],[w31,w9,w0,w1,w2,w96,w5,w4],[w31,w197,w9,w0,w1,w2,w5,w4],[w31,w0,w1,w2,w5,w34],[w31,w42,w0,w1,w2,w5],[w31,w0,w1,w2,w5,w13],[w23,w31,w0,w1,w2,w5],[w9,w0,w1,w2,w5,w3,w6,w34],[w12,w9,w0,w1,w2,w5,w3,w34],[w42,w9,w0,w1,w22,w2,w5,w3],[w42,w9,w0,w1,w2,w5,w3,w6],[w16,w42,w9,w0,w1,w2,w5,w3],[w12,w42,w9,w0,w1,w2,w5,w3],[w45,w0,w2,w5,w3,w4],[w9,w0,w7,w22,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_3 : LevelN true s19_T 7 s19_d_7_3 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 619 [17523988771329138587,15299587703812877057,8879674808988544825,13937287704614290763,14335322081467572020,1492859077547760403,16166546395651761438,10777554886835716369,16221477538039541141,17786675175977999959,3332971452757309105,13551149971529804587,12690569490680448757,12799048953301765616,4997688227043258774,17370585725387464513,12779928861610564421,17972483982517801413,4176448839914445782,359747809364095155,17788657637280058853,2166764125590712349,6764721392158917093,11669141102991106206,15192526378167039409,17609934292410824118,2159105720864168912,17847592759876475872,1564669740169780130,3941792459669970011,5764625184036159967,12707850829209534544,6557259877825119669,5755676970496756491,13164837204835507697,411716212263618229,1080303039446901854,12530424828473122395,18307661023401610142,12818403472500974850,5778084366093517280,2164857314173116638,9014655453826692064,4721262778515404447,17379728782741670748,3563207072970144531,10050682446488318253,17383634070287627439,13200295992462127993,12946456890381095701,2162264047353731255,136266916588032484,137555386244916286,16230412186362700062,2175766515421306457,16429164632158031840,136073377241914882,6554905073718070014,4993121024363065723,7520755960598435268,2158996066630351007,2259482698843100225,2158456340131198142,1780527937030409073,13120596160922579275,13092398815963772340,6578364934801110548,2165634415982666123,16483489077973941871,2094701484697746945,325118923398784623]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_4 : List (List Nat) := [[w9,w0,w7,w2,w5,w3,w6,w4],[w16,w9,w0,w7,w2,w5,w3,w4],[w12,w9,w0,w7,w2,w5,w3,w4],[w45,w1,w2,w5,w3,w4],[w9,w1,w7,w22,w2,w5,w3,w4],[w9,w1,w7,w2,w5,w3,w6,w4],[w16,w9,w1,w7,w2,w5,w3,w4],[w12,w9,w1,w7,w2,w5,w3,w4],[w69,w0,w1,w2,w5,w14,w3,w4],[w69,w0,w1,w2,w5,w3,w4],[w68,w9,w0,w2,w5,w14,w3,w4],[w9,w0,w1,w5,w14,w3,w6,w4],[w16,w9,w0,w1,w5,w14,w3,w4],[w9,w0,w1,w2,w14,w3,w26,w4],[w9,w0,w1,w2,w14,w3,w13],[w9,w0,w1,w2,w5,w3,w97,w4],[w98,w9,w0,w1,w2,w5,w3,w4],[w9,w0,w1,w2,w5,w3,w99,w4],[w46,w9,w0,w1,w5,w3,w6,w4],[w9,w0,w1,w2,w54,w5,w3,w4],[w0,w1,w2,w54,w5,w3,w4],[w9,w0,w1,w2,w5,w15,w3,w4],[w9,w0,w1,w2,w15,w3,w4],[w23,w9,w0,w1,w22,w2,w5,w3],[w201,w0,w1,w2,w5,w3,w6,w4],[w37,w9,w0,w1,w2,w5,w3,w4],[w37,w0,w1,w2,w5,w3,w6,w4],[w37,w0,w1,w2,w5,w3,w4],[w9,w0,w49,w2,w5,w3,w6,w4],[w55,w9,w0,w2,w5,w3,w6,w4],[w9,w0,w1,w2,w5,w6,w26,w4],[w36,w9,w0,w1,w2,w5,w6,w4],[w57,w9,w0,w1,w2,w5,w3,w4],[w9,w0,w1,w2,w5,w3,w6,w13],[w23,w9,w0,w1,w2,w5,w3,w6],[w9,w0,w1,w2,w5,w3,w43,w6],[w25,w9,w0,w1,w2,w5,w3,w6],[w9,w150,w0,w1,w2,w5,w3,w4],[w9,w0,w1,w2,w5,w100,w3,w4],[w9,w0,w1,w2,w5,w3,w6,w4],[w16,w23,w9,w0,w1,w2,w5,w3],[w9,w124,w0,w1,w2,w5,w3,w4],[w9,w0,w1,w2,w5,w101,w3,w4],[w12,w9,w0,w1,w2,w5,w26,w4],[w12,w9,w0,w1,w2,w5,w3,w13],[w23,w12,w9,w0,w1,w2,w5,w3],[w102,w9,w0,w1,w2,w5,w3,w4],[w9,w0,w1,w2,w103,w5,w3,w4],[w323,w0,w1,w2,w5,w3],[w324,w0,w1,w2,w5,w3],[w17,w0,w7,w22,w2,w5,w3,w4],[w17,w0,w7,w2,w5,w3,w6,w4],[w16,w17,w0,w7,w2,w5,w3,w4],[w12,w17,w0,w7,w2,w5,w3,w4],[w11,w1,w7,w22,w2,w5,w3,w4],[w11,w1,w7,w2,w5,w3,w6,w4],[w16,w11,w1,w7,w2,w5,w3,w4],[w12,w11,w1,w7,w2,w5,w3,w4],[w0,w7,w22,w2,w5,w27,w3,w4],[w0,w7,w2,w5,w27,w3,w6,w4],[w16,w0,w7,w2,w5,w27,w3,w4],[w12,w0,w7,w2,w5,w27,w3,w4],[w24,w0,w7,w22,w2,w5,w3,w4],[w24,w0,w7,w2,w5,w3,w6,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_4 : LevelN true s19_T 7 s19_d_7_4 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 824 [1005480370620529327,18163544053376815747,16203476950756434566,5669991234685509105,2157261463679918110,17618941495857217858,16932882968673645770,7070071006000427447,1946038206344598049,833648625108851463,2251240929769011467,1112250698195656448,12273428631089281264,3870599649148662607,3486618643829491706,13129602744294003191,3869537621044312516,3676659185722805115,17735701999510382080,229684757269250114,238530271764309600,4527729801856574192,5914554180392588043,4548454895903136840,3509226562207068939,17813359729175367857,5549760854925620067,18117886707671035919,13910386802438184097,1102610180342931269,8178802417365096208,2157713215110033867,2158123484213428003,10502695193371417411,12949311137658936379,3580207718229342659,9195307455057331185,2265522886960563650,3593795483002942268,3720850673258981880,5447416072274714105,17523377831960536732,14752861972060950010,5490414936032222713,17535672518510128118,7483139606430847015,3412674189683323979,17775491072841945595,12788418801831108371,296673740139134052,18201140797678686753,10466114518744243065,12948889349614153081,17329634947739426290,17600595092936862999,16101527511260681245,13754239184049926928,16115449697979565472,8024065157286117344,5438994525737388853,12944459905669026544,12966725668507491824,3509198072632204353,217117495056878459,2158965024560136671,7188903840265755828,522944235785891887,4746566079223821988,14140176044730762429,9165022771382871221,5474479248148134563,11256658434744896311,13164357320612974987,1804599674121008688,447646678698589466,3428184008165641083,2157723109597246908,6562822134351092529,17704659163532581681,3473876525822030819,339938991567795190,6562689345057391451,5438994523725609498,15928667015948670394,5430784541293516211,2182842516081999902,16149427777247956960,16429178731257405001,1184974598493371905,2159277219619622674,6351332745483862533,3521611826190025855,16071097820931950460,5025744733397536048,3748495851979092191,8439168793915098815,238083912]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_5 : List (List Nat) := [[w16,w24,w0,w7,w2,w5,w3,w4],[w24,w12,w0,w7,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w3,w79,w4],[w20,w0,w1,w30,w5,w3,w4],[w0,w1,w30,w40,w2,w3,w4],[w10,w0,w1,w30,w2,w3,w4],[w0,w1,w30,w32,w2,w5,w3,w4],[w0,w1,w30,w32,w2,w5,w4],[w0,w1,w30,w7,w5,w3,w6,w4],[w12,w0,w1,w30,w7,w5,w3,w4],[w20,w0,w1,w5,w3,w4],[w0,w1,w30,w7,w5,w3,w79,w4],[w151,w0,w1,w30,w7,w5,w3,w4],[w0,w1,w30,w40,w3,w4],[w10,w0,w1,w30,w3,w4],[w0,w1,w30,w32,w5,w3,w4],[w0,w1,w30,w32,w5,w4],[w21,w0,w1,w30,w5,w4],[w0,w1,w30,w44,w5,w3],[w36,w0,w1,w30,w5,w3,w4],[w23,w0,w1,w30,w5,w3],[w325,w0,w1,w2,w3,w4],[w326,w0,w1,w2,w5,w4],[w0,w1,w7,w2,w5,w3,w106,w4],[w60,w0,w1,w7,w2,w5,w3,w4],[w10,w20,w0,w1,w2,w3,w4],[w21,w20,w0,w1,w2,w5,w3,w4],[w21,w20,w0,w1,w2,w5,w4],[w35,w20,w0,w1,w2,w5,w3],[w20,w0,w1,w7,w22,w5,w3,w4],[w20,w0,w1,w7,w5,w3,w6,w4],[w16,w20,w0,w1,w7,w5,w3,w4],[w20,w12,w0,w1,w7,w5,w3,w4],[w130,w20,w0,w1,w7,w5,w3,w4],[w20,w0,w1,w7,w5,w3,w106,w4],[w60,w20,w0,w1,w7,w5,w3,w4],[w20,w0,w1,w7,w131,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_5 : LevelN true s19_T 7 s19_d_7_5 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 628 [17965386041445447475,2763972306048623901,2162334238159042244,16321685395078863629,4303279463025618563,12819499536881811940,2180704752724193281,16078409573255476192,2731536699357023569,12818437147042118322,2184054365401456122,8736320400328732919,15264879526443770335,2971642349859929632,951981291386183170,14203783678210990141,6568305835884040671,16115482695794189746,2763902911827017041,16185530115279677470,7052501743545818695,12851909183422209526,7052414580657144933,18313425381376794104,17446696496467929092,9079789588434788228,10223943019482980836,10817077541246839710,5724611700552771044,59628035439922551,16293535132405735966,7052370034863013967,16437577769216431066,16149445500383411713,2180270666213891649,16149430972675138528,2462908126022722993,1608977887561728,16166521565308012132,6773948331097083497,9359075986317902310,16906106055111600670,16190979552122641989,11940133734271475237,17634251369444941299,17556637101291914781,2172952236939850583,14231293587273949672,8644236303789071939,13517479110574929695,8205325472036076458,9154577747993921523,13256752183349788858,2162328051913552351,136266882266046948,7359550306611053232,18186062490176202376,18068969601619884939,2524340697689992363,5419833607821928239,2828894842723098540,5416190428119791603,3977289465514117823,12045656436934391583,13366465231354715938,16082584625076444660,6577540192733704833,13484736187123375603,2598010184468919474,17634828646573094324,2823514009759488029,16090156532492672499,298378803382451329]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_6 : List (List Nat) := [[w20,w0,w1,w40,w3,w4],[w10,w20,w0,w1,w3,w4],[w20,w0,w1,w32,w5,w4],[w21,w20,w0,w1,w5,w3,w4],[w21,w20,w0,w1,w5,w4],[w20,w0,w1,w44,w5,w3],[w35,w20,w0,w1,w5,w3],[w20,w0,w1,w5,w3,w13],[w23,w20,w0,w1,w5,w3],[w10,w0,w1,w2,w3,w4],[w0,w1,w40,w32,w2,w4],[w21,w0,w1,w40,w2,w4],[w0,w1,w40,w44,w2,w3],[w35,w0,w1,w40,w2,w3],[w0,w1,w40,w7,w22,w2,w3,w4],[w0,w1,w40,w7,w2,w3,w6,w4],[w16,w0,w1,w40,w7,w2,w3,w4],[w12,w0,w1,w40,w7,w2,w3,w4],[w171,w0,w1,w5,w3,w4],[w0,w1,w22,w2,w5,w83,w3,w4],[w0,w1,w2,w5,w83,w3,w6,w4],[w16,w0,w1,w2,w5,w83,w3,w4],[w12,w0,w1,w2,w5,w83,w3,w4],[w172,w0,w1,w2,w5,w4],[w10,w0,w1,w32,w2,w3,w4],[w10,w0,w1,w32,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_6 : LevelN true s19_T 7 s19_d_7_6 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 436 [2442110097503977954,136372456855300318,16725849909638586910,9808265501626342897,16455741692722184671,2180270114914967073,11808471491255635426,2440984541237327663,18122317903549111874,2180833066210211869,16337926675844955007,2198286712715615873,2585170132407828960,2442272474080077854,16437577769753897182,2171267450340384289,8655342897507205608,6812225260498813407,16375387176423144928,4170366516360912449,13691479558273884190,4884915824745156066,16190018578931507806,2162264512296918587,16717899332524973675,137363079148371462,2171267965247163112,137604042959225320,12324173078985574120,2243234476958192095,17596705001583326002,2962795379551231824,2788643921997378098,4014034048650292018,7724752110491283234,16008583767214160715,8246315157496400360,11149351663149879775,11885203174081317643,3974220022903255714,8482856885567466407,12819529489126757322,136266916638370272,14380521012288938718,17911342642327857843,13691479558298287319,17567013684492799458,98875677]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_7 : List (List Nat) := [[w21,w10,w0,w1,w2,w3,w4],[w21,w10,w0,w1,w2,w4],[w10,w0,w1,w44,w2,w3],[w35,w10,w0,w1,w2,w3],[w10,w0,w1,w7,w22,w2,w3,w4],[w10,w0,w1,w7,w2,w3,w6,w4],[w16,w10,w0,w1,w7,w2,w3,w4],[w10,w12,w0,w1,w7,w2,w3,w4],[w10,w0,w1,w2,w14,w3,w4],[w10,w46,w0,w1,w2,w3,w4],[w10,w0,w1,w22,w2,w5,w3,w4],[w10,w0,w1,w2,w5,w3,w6,w4],[w16,w10,w0,w1,w2,w5,w3,w4],[w10,w12,w0,w1,w2,w5,w3,w4],[w10,w0,w1,w2,w3,w26,w4],[w10,w36,w0,w1,w2,w3,w4],[w10,w0,w1,w2,w3,w13],[w10,w23,w0,w1,w2,w3],[w204,w10,w0,w1,w2,w3,w4],[w73,w10,w0,w1,w2,w3,w4],[w205,w10,w0,w1,w2,w3,w4],[w122,w10,w0,w1,w2,w3,w4],[w115,w10,w0,w1,w2,w3],[w123,w10,w0,w1,w2,w3],[w10,w0,w1,w22,w2,w3,w4],[w10,w0,w1,w2,w3,w6,w4],[w16,w10,w0,w1,w2,w3,w4],[w10,w12,w0,w1,w2,w3,w4],[w0,w1,w7,w2,w105,w5,w3,w4],[w21,w0,w1,w32,w2,w5,w4],[w0,w1,w32,w7,w2,w5,w6,w4],[w16,w0,w1,w32,w7,w2,w5,w4],[w21,w0,w1,w2,w5,w4],[w0,w1,w32,w7,w2,w105,w5,w4],[w202,w0,w1,w32,w7,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_7 : LevelN true s19_T 7 s19_d_7_7 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 766 [14492014817958568416,2171825865886446975,2161325261790769640,2171262915907280889,4187782225743180264,16149488121967583711,2198286712783281703,11664145231445371872,9952383026168733173,9359146612789486560,17004683895920517150,4808188469784469452,7492497511239822088,16991054579016785724,17911342899490053940,16079397878562285853,2157834170031404705,17950782413583594474,11664079202025972191,729006760659328511,8101984156868190687,1794816820605442,14986836102290080258,16952608591085827008,2164718673198187755,5412757960999305250,17866307825567022251,12816969985600456619,13377693090088422071,17870212285610989808,2157479242627939151,8106115301226237899,17747462421191188227,13372788817439533836,2949923847386719408,662112836750794556,144728756668502160,16715869297225238528,354635655885741995,2161922091646984370,4353887902301159458,2157752325298716843,2162771121204640955,16126313829783035963,3098523822730425281,2085219268173004768,771454600732389855,13970072585757524512,770120947591269047,153134184410505038,4105525699853420672,5544459642634941500,2157752863768231936,9223970187534000092,4614698473086757640,14722071484910857195,16116985037359940547,5674170495499039185,16081542790571117808,1368537815423648721,4646903340690372047,919261668757649120,11321482977689208830,2160244381830525099,9259440574339805373,5382064040362905259,16108282929908796084,14780236535316151745,162772592261871856,13452502546694977544,16135065806466501834,5318470420708376273,12993149815738598434,14734932189484109502,13839031622596038315,11321477519044845043,13453676212354302500,14108286465891625802,4008961206204101580,14134464643121779167,15218738641642267286,209485724760940035,136266898550853467,7275725585844531376,2582041289092018738,2862245917212085042,714064812383004702,3899541748430529566,13311112036452820211,4421182588677316423,8490002276147]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_8 : List (List Nat) := [[w0,w1,w32,w44,w2,w5],[w35,w0,w1,w32,w2,w5],[w0,w1,w32,w2,w5,w13],[w23,w0,w1,w32,w2,w5],[w327,w0,w1,w5,w3,w4],[w328,w0,w1,w2,w3,w4],[w0,w1,w7,w2,w107,w5,w3,w4],[w35,w21,w0,w1,w2,w5,w3],[w21,w0,w1,w7,w22,w2,w5,w4],[w21,w0,w1,w7,w2,w5,w6,w4],[w21,w16,w0,w1,w7,w2,w5,w4],[w21,w12,w0,w1,w7,w2,w5,w4],[w152,w21,w0,w1,w7,w2,w5,w4],[w21,w0,w1,w7,w2,w107,w5,w4],[w60,w21,w0,w1,w7,w2,w5,w4],[w21,w0,w1,w7,w153,w2,w5,w4],[w21,w0,w1,w44,w2,w5],[w35,w21,w0,w1,w2,w5],[w21,w0,w1,w2,w5,w14,w4],[w21,w0,w1,w2,w5,w13],[w21,w23,w0,w1,w2,w5],[w0,w1,w44,w7,w22,w2,w5,w3],[w0,w1,w44,w7,w2,w5,w3,w6],[w16,w0,w1,w44,w7,w2,w5,w3],[w12,w0,w1,w44,w7,w2,w5,w3],[w35,w0,w1,w7,w2,w5,w3,w6],[w35,w12,w0,w1,w7,w2,w5,w3],[w0,w1,w70,w2,w5,w14,w3,w4],[w0,w1,w70,w2,w5,w3,w4],[w0,w1,w7,w5,w14,w3,w6,w4],[w16,w0,w1,w7,w5,w14,w3,w4],[w0,w1,w7,w2,w14,w3,w26,w4],[w0,w1,w7,w2,w14,w3,w13],[w0,w1,w7,w2,w5,w3,w97,w4],[w98,w0,w1,w7,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w3,w99,w4],[w46,w0,w1,w7,w5,w3,w6,w4],[w61,w0,w1,w7,w2,w5,w3,w4],[w61,w0,w1,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w15,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_8 : LevelN true s19_T 7 s19_d_7_8 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 700 [137555385178402786,16437718499725534238,16149481234712641029,216205981676089775,4638221495687045888,16725847710610014176,16149358089410354849,801079880168104115,4746998417058947102,17544095305721318174,4806093919294310685,17734755190801695787,15125407663743614892,9523175927422237944,12930361587805398448,423865638173875702,17778099558556254431,13615984809369135389,13677188026443501044,15402189639394991605,17778381034369461400,6574654009399511581,12938097472235289023,13793156501907906037,7209688575403488701,6573599551645506356,9161923098538795487,5340696018061056810,5062291218996628827,2162261848313725410,2442215444537314786,16725845511587883038,637789172527921361,411430518191153694,2314850599500974939,410355722522492928,6774640186946932571,483493426501787227,6587458935766060286,16149445773130727531,6954719458162122313,12888772111137300959,16094610912504493237,13021524874446114529,5417776868837957108,16090036949681841586,6585865900836566945,14174438505347763019,13616561728000882246,2484662257802408415,2159402843124199903,17304829898066459562,5765190332982615841,12714136855053730129,10426036664892617137,16069440506264496955,17295777360638768369,2161656559173754665,17747464513371454031,933150067942989597,6605765485011530207,13021511101897973235,3460570877133790711,3461000779796443235,5404580092808736771,12443197212084012619,16072008411362575374,2357287488796109809,5407472616635783986,2157421356716865403,17525595524099519183,2406253568365802487,13505242749710903061,17495536631998707503,1258512531708829607,17230199476718828471,10304286524721535771,3062211541055905264,13457516220886736786,18071744306350371506,3988056158536409133,2346132652997725171,5098922362806777273]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_9 : List (List Nat) := [[w0,w1,w7,w2,w15,w3,w4],[w23,w0,w1,w7,w22,w2,w5,w3],[w0,w1,w33,w7,w2,w5,w3,w4],[w0,w1,w33,w2,w5,w3,w6,w4],[w0,w1,w33,w2,w5,w3,w4],[w206,w0,w1,w2,w5,w3,w6,w4],[w0,w1,w7,w2,w5,w6,w26,w4],[w36,w0,w1,w7,w2,w5,w6,w4],[w57,w0,w1,w7,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w3,w6,w13],[w23,w0,w1,w7,w2,w5,w3,w6],[w0,w1,w7,w2,w5,w3,w43,w6],[w25,w0,w1,w7,w2,w5,w3,w6],[w0,w1,w154,w7,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w100,w3,w4],[w0,w1,w7,w2,w5,w3,w6,w4],[w16,w23,w0,w1,w7,w2,w5,w3],[w0,w1,w125,w7,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w101,w3,w4],[w12,w0,w1,w7,w2,w5,w26,w4],[w12,w0,w1,w7,w2,w5,w3,w13],[w23,w12,w0,w1,w7,w2,w5,w3],[w102,w0,w1,w7,w2,w5,w3,w4],[w0,w1,w7,w2,w103,w5,w3,w4],[w0,w1,w329,w2,w5,w3],[w0,w1,w330,w2,w5,w3],[w0,w1,w22,w2,w5,w84,w3,w4],[w0,w1,w2,w5,w84,w3,w6,w4],[w16,w0,w1,w2,w5,w84,w3,w4],[w12,w0,w1,w2,w5,w84,w3,w4],[w108,w0,w1,w22,w2,w5,w3,w4],[w108,w0,w1,w2,w5,w3,w6,w4],[w16,w108,w0,w1,w2,w5,w3,w4],[w108,w12,w0,w1,w2,w5,w3,w4],[w17,w11,w0,w22,w2,w5,w3,w4],[w17,w11,w0,w2,w5,w3,w6,w4],[w16,w17,w11,w0,w2,w5,w3,w4],[w12,w17,w11,w0,w2,w5,w3,w4],[w17,w11,w1,w22,w2,w5,w3,w4],[w17,w11,w1,w2,w5,w3,w6,w4],[w16,w17,w11,w1,w2,w5,w3,w4],[w12,w17,w11,w1,w2,w5,w3,w4],[w207,w0,w1,w2,w5,w14,w3,w4],[w17,w68,w0,w2,w5,w14,w3,w4],[w17,w0,w1,w5,w14,w3,w6,w4],[w16,w17,w0,w1,w5,w14,w3,w4],[w17,w0,w1,w2,w14,w3,w26,w4],[w17,w0,w1,w2,w14,w3,w13],[w17,w0,w1,w2,w5,w3,w97,w4],[w98,w17,w0,w1,w2,w5,w3,w4],[w17,w0,w1,w2,w5,w3,w99,w4],[w46,w17,w0,w1,w5,w3,w6,w4],[w17,w0,w1,w2,w5,w15,w3,w4],[w17,w0,w1,w2,w15,w3,w4],[w23,w17,w0,w1,w22,w2,w5,w3],[w208,w0,w1,w2,w5,w3,w6,w4],[w0,w1,w155,w2,w5,w3,w6,w4],[w17,w0,w49,w2,w5,w3,w6,w4],[w17,w55,w0,w2,w5,w3,w6,w4],[w17,w0,w1,w2,w5,w6,w26,w4],[w36,w17,w0,w1,w2,w5,w6,w4],[w57,w17,w0,w1,w2,w5,w3,w4],[w17,w0,w1,w2,w5,w3,w6,w13],[w23,w17,w0,w1,w2,w5,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_9 : LevelN true s19_T 7 s19_d_7_9 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 680 [9154771261471781679,5777542190160215988,3312173187406723003,16121230762868421472,17706344779372951554,5471343554118508061,13525096607962023563,207019672354028235,3918697782667657290,2157277195464285427,16125128911314102789,14940962586623865489,965092455460314623,1287959322168581949,16074777677000941055,979382627127391057,5700177228321463161,12951792737702476182,16085497961796989619,953933255459862769,17443249571637498591,8728554361382187309,17603281283213169375,85000285572518189,10421081012484223755,1237922213969222507,17781392348488092427,5407482512240434011,2390837127105689211,7002528912372969520,17525319442148051820,6931093899988691741,1359888124143066938,7226983021909388792,12394714363868602170,2158134282790448634,2158129860661015530,8846841029474806779,5416188845485264698,17525330562918018118,17402436017651561276,2158831375986319234,2716288234001423151,10318691620181292473,3703559797582007090,4014033602662875615,11939970728607505152,807764872683805474,3648638274783378251,487650223252226527,12971404866311886078,16478671358673177347,4623789450547756545,2162264047269855275,16118715080333988575,12304166200140187456,651776682331529024,1004532712252405177,5625804109993612420,16643352114767610079,12630697956712046352,1287953598149248042,16068881812235099644,15778714097277684032,9991818711791681199,16082967728278875637,3615812023133144098,3311940335258689787,16169693999923212306,16921188041113087479,793051659417293888,3461715878187436849,14992504948656837343,6123977214121881082,2512835066593490875,14793029875848821047,14965499906971530575,2512870251090132925,4613131735564289609,13992115744500490975,9992962967880988842,3615809961845776197,3311126769663213744,3311309968271213793,4612816398756117507]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_10 : List (List Nat) := [[w17,w0,w1,w2,w5,w3,w43,w6],[w25,w17,w0,w1,w2,w5,w3,w6],[w17,w0,w1,w2,w5,w100,w3,w4],[w16,w23,w17,w0,w1,w2,w5,w3],[w17,w0,w1,w2,w5,w101,w3,w4],[w12,w17,w0,w1,w2,w5,w26,w4],[w12,w17,w0,w1,w2,w5,w3,w13],[w23,w12,w17,w0,w1,w2,w5,w3],[w102,w17,w0,w1,w2,w5,w3,w4],[w17,w0,w1,w2,w103,w5,w3,w4],[w0,w1,w22,w2,w5,w75,w3,w4],[w0,w1,w2,w5,w75,w3,w6,w4],[w16,w0,w1,w2,w5,w75,w3,w4],[w12,w0,w1,w2,w5,w75,w3,w4],[w119,w0,w1,w22,w2,w5,w3,w4],[w119,w0,w1,w2,w5,w3,w6,w4],[w16,w119,w0,w1,w2,w5,w3,w4],[w119,w12,w0,w1,w2,w5,w3,w4],[w11,w0,w22,w2,w5,w27,w3,w4],[w11,w0,w2,w5,w27,w3,w6,w4],[w16,w11,w0,w2,w5,w27,w3,w4],[w12,w11,w0,w2,w5,w27,w3,w4],[w24,w11,w0,w22,w2,w5,w3,w4],[w24,w11,w0,w2,w5,w3,w6,w4],[w16,w24,w11,w0,w2,w5,w3,w4],[w24,w12,w11,w0,w2,w5,w3,w4],[w0,w209,w1,w2,w5,w14,w3,w4],[w11,w0,w1,w5,w14,w3,w6,w4],[w16,w11,w0,w1,w5,w14,w3,w4],[w11,w0,w1,w2,w14,w3,w26,w4],[w11,w0,w1,w2,w14,w3,w13],[w11,w0,w1,w2,w5,w3,w97,w4],[w98,w11,w0,w1,w2,w5,w3,w4],[w11,w0,w1,w2,w5,w3,w99,w4],[w46,w11,w0,w1,w5,w3,w6,w4],[w11,w0,w1,w2,w5,w15,w3,w4],[w11,w0,w1,w2,w15,w3,w4],[w23,w11,w0,w1,w22,w2,w5,w3],[w156,w0,w1,w2,w5,w3,w6,w4],[w0,w210,w1,w2,w5,w3,w6,w4],[w11,w0,w1,w2,w5,w6,w26,w4],[w36,w11,w0,w1,w2,w5,w6,w4],[w57,w11,w0,w1,w2,w5,w3,w4],[w11,w0,w1,w2,w5,w3,w6,w13],[w23,w11,w0,w1,w2,w5,w3,w6],[w11,w0,w1,w2,w5,w3,w43,w6],[w25,w11,w0,w1,w2,w5,w3,w6],[w11,w0,w1,w2,w5,w100,w3,w4],[w16,w23,w11,w0,w1,w2,w5,w3],[w11,w0,w1,w2,w5,w101,w3,w4],[w12,w11,w0,w1,w2,w5,w26,w4],[w12,w11,w0,w1,w2,w5,w3,w13],[w23,w12,w11,w0,w1,w2,w5,w3],[w102,w11,w0,w1,w2,w5,w3,w4],[w11,w0,w1,w2,w103,w5,w3,w4],[w24,w0,w161,w2,w5,w3,w4],[w331,w0,w1,w2,w5,w3,w4],[w36,w0,w1,w161,w2,w5,w3,w4],[w332,w0,w1,w5,w3,w4],[w0,w1,w2,w333,w5,w3,w4],[w0,w334,w1,w5,w3,w4],[w335,w0,w1,w2,w5,w3,w4],[w0,w1,w336,w2,w5,w3,w4],[w0,w1,w2,w337,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_10 : LevelN true s19_T 7 s19_d_7_10 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 572 [8956853578072193700,3313561769873649140,6947594142832844770,1441226648773988372,158434661655777696,3687867880182843207,5262253596978989728,3312691586288973577,3665694959367745619,13371383502755389254,16433055049823680805,4485830730045129812,4674466151845671647,8192961694973317967,3313579361893035506,14714068252713054419,16069694492514856448,9080583272930151218,1453013691034055391,2355999096319413314,3665687301970758724,11758326000000320053,13006194299323268440,17522929401351311611,7371149822850515679,3314388600961961803,17009009672411340546,4912850237078178828,16087107655411565668,523225982969967938,4774977445410561803,290538110183464844,16089329858329652724,14171231733818853698,4788502858356154184,4614292144558357826,14142044082276679684,6153612230953271576,12763781893384077792,795897466182547313,17431215358969295801,30285568898245901,7159416319587020985,16149457327054512414,1267647919907941985,7766499175793920,16157555552805157147,3593905977190910627,16149457327054084955,8582473448337452641,12734239692756965147,1808160320144489360,288238447737454601,13364310604374317424,8753046171380003507,42668749979189265,3110645489387372571,59]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_11 : List (List Nat) := [[w0,w338,w1,w5,w3,w4],[w0,w1,w2,w339,w5,w3,w4],[w0,w1,w52,w14,w3,w13],[w0,w340,w2,w5,w3,w4],[w341,w0,w2,w5,w3,w4],[w342,w0,w1,w2,w5,w4],[w0,w343,w2,w5,w3,w4],[w344,w0,w2,w5,w3,w4],[w345,w0,w1,w2,w3,w4],[w0,w1,w2,w211,w5,w3],[w0,w1,w2,w346,w5,w3],[w24,w0,w162,w2,w5,w3,w4],[w212,w0,w1,w2,w5,w3,w4],[w0,w1,w162,w2,w5,w3,w13],[w347,w0,w1,w2,w5,w3,w4],[w348,w0,w1,w2,w5,w3,w4],[w349,w0,w1,w2,w5,w3,w4],[w38,w0,w1,w22,w2,w28,w3,w4],[w38,w0,w1,w2,w28,w3,w6,w4],[w16,w38,w0,w1,w2,w28,w3,w4],[w38,w12,w0,w1,w2,w28,w3,w4],[w0,w1,w2,w350,w5,w3,w4],[w0,w1,w351,w2,w5,w3,w4],[w63,w0,w76,w2,w5,w3,w4],[w0,w1,w22,w2,w28,w27,w3,w4],[w0,w1,w2,w28,w27,w3,w6,w4],[w16,w0,w1,w2,w28,w27,w3,w4],[w12,w0,w1,w2,w28,w27,w3,w4],[w0,w76,w1,w22,w2,w5,w3,w4],[w0,w76,w1,w2,w5,w3,w6,w4],[w16,w0,w76,w1,w2,w5,w3,w4],[w12,w0,w76,w1,w2,w5,w3,w4],[w85,w0,w1,w22,w2,w5,w3,w4],[w85,w0,w1,w2,w5,w3,w6,w4],[w16,w85,w0,w1,w2,w5,w3,w4],[w12,w85,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w352,w3,w4],[w0,w353,w1,w2,w5,w3,w4],[w0,w1,w2,w28,w15,w3,w4],[w126,w0,w1,w2,w5,w28,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_11 : LevelN true s19_T 7 s19_d_7_11 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 677 [2164718500929470951,136900200931636659,510894683069802014,6499488119296542,3110645480260567067,2190403292266487867,16148500896116796384,16370138530986352689,714627926873759329,16924014924666102654,16869933478222003721,16887937760946938033,138167174570327557,16293472931556669162,16149358089947242113,801255767668809907,135303611128471582,425060208246909470,4818575514849633886,135956469190254186,8501287611209470,9228190104911261739,122081532869707946,9775750946481054224,266471812941679512,12983301582471948318,7124765262181589472,4818574531632325088,234946619763863995,8225573004704360256,3115242655951063067,8723920127489227563,12950532362785109794,8685071113849647794,4294033926593935767,4818613122694327083,17594792846701170172,16148520340781741325,1232674954197234242,4263549007066872091,587756997788677888,12734239181655648030,6062408302521432976,4818570138752376917,18002024280364019790,8769850226019202093,5971574548335710943,6416395242593902337,1005504806884925274,6599099793590925141,8648964523926705241,623825861543678687,9874572123816457344,2963896436652048392,10376604779395313673,13338417117099440469,1232713781373705729,16157555552804808987,18212298705205400371,16389571301433365293,5971554936370198290,1275421077454543668,12856823]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_12 : List (List Nat) := [[w126,w0,w1,w2,w5,w3,w4],[w86,w0,w1,w22,w2,w5,w28,w4],[w0,w1,w2,w5,w132,w28,w3,w4],[w0,w1,w2,w5,w132,w3,w4],[w0,w1,w354,w2,w5,w28,w3,w4],[w355,w0,w1,w5,w3,w4],[w173,w0,w1,w2,w5,w4],[w0,w1,w109,w22,w2,w5,w3,w4],[w0,w1,w109,w2,w5,w3,w6,w4],[w16,w0,w1,w109,w2,w5,w3,w4],[w12,w0,w1,w109,w2,w5,w3,w4],[w0,w87,w1,w22,w2,w5,w3,w4],[w0,w87,w1,w2,w5,w3,w6,w4],[w16,w0,w87,w1,w2,w5,w3,w4],[w12,w0,w87,w1,w2,w5,w3,w4],[w38,w24,w0,w1,w22,w2,w3,w4],[w38,w24,w0,w1,w2,w3,w6,w4],[w16,w38,w24,w0,w1,w2,w3,w4],[w38,w24,w12,w0,w1,w2,w3,w4],[w38,w0,w1,w2,w15,w3,w4],[w38,w57,w0,w1,w2,w3,w4],[w24,w0,w163,w2,w5,w3,w4],[w356,w0,w1,w2,w5,w3,w4],[w0,w1,w163,w2,w5,w3,w13],[w0,w1,w2,w225,w3,w13],[w357,w0,w1,w2,w5,w4],[w0,w1,w358,w2,w5,w3,w4],[w0,w359,w1,w2,w5,w3,w4],[w0,w360,w1,w2,w5,w4],[w0,w1,w2,w361,w5,w3,w4],[w0,w362,w1,w2,w5,w4],[w0,w1,w2,w14,w3,w50,w13],[w0,w1,w2,w5,w213,w3,w4],[w226,w0,w1,w2,w3,w13],[w24,w0,w112,w2,w5,w3,w4],[w157,w0,w1,w2,w5,w3,w4],[w0,w1,w112,w2,w5,w14,w3,w4],[w0,w1,w112,w2,w5,w3,w13],[w363,w0,w1,w2,w5,w3,w4],[w364,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w365,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_12 : LevelN true s19_T 7 s19_d_7_12 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 814 [12930440741283541431,10531978981981229489,16124063088586206011,16078489683422821954,2108493019323692880,4060087372282442011,2175549857831942515,10613642003423663993,9934974355666534890,12819529372411617438,4746968322256308704,8603333208224030750,17326805677222107834,3310349483567777037,17624043227289528453,12734398156046304525,5407578275356182884,1004484333710824566,8392828300436329621,17344820066062275733,4667187099012998413,17415194619735772660,4009661608209904941,7257889000033298291,11718997556303377590,13451709888492073778,4035527838032605360,1953187871565912192,12041386370252472456,4263549007145044090,4890984640772211168,13033447008883656196,4630228457450812084,18084784437739584,289356551003833348,16373755859072769588,2163332239220285073,1432178001337782756,16159079930257082135,13364310604374317425,16150226151522087603,13295109517654725041,6774454745084548497,6571696468319537931,1576293189401068000,8462271564521277721,12876839244692193717,792912818576688050,16149417745655749387,27931856873725517,960074875462180960,1799557815676976,8286632489785528721,1977558737387368475,960075458677158663,11386140763511918992,792074638916795907,1563693771759399395,1954005132445779969,1950369878305179675,3115242655958203047,1032132586742233899,1992562413172688560,16071280014766527199,288235246656340322,3310216211279000672,16087617308119276533,9759607784013300066,3115244272501136248,12759182777578961707,13340385267861138033,9595246102294213299,8194047953341626245,266471812943221219]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_13 : List (List Nat) := [[w47,w0,w1,w2,w14,w3,w13],[w366,w0,w1,w2,w5,w3,w4],[w0,w367,w1,w2,w5,w3],[w368,w0,w1,w2,w5,w3],[w369,w0,w1,w5,w3,w4],[w0,w1,w2,w370,w5,w3,w4],[w0,w1,w2,w5,w214,w3,w4],[w227,w0,w1,w2,w5,w3,w13],[w0,w1,w2,w371,w5,w3,w4],[w0,w1,w2,w5,w372,w4],[w0,w1,w2,w373,w3,w4],[w53,w0,w1,w14,w3,w13],[w0,w1,w2,w215,w5,w3],[w374,w0,w1,w2,w5,w3],[w0,w1,w2,w5,w375,w3,w4],[w36,w228,w0,w1,w2,w5,w3,w4],[w0,w1,w174,w5,w3,w4],[w0,w1,w2,w5,w175,w4],[w77,w0,w1,w22,w2,w5,w3,w4],[w77,w0,w1,w2,w5,w3,w6,w4],[w16,w77,w0,w1,w2,w5,w3,w4],[w12,w77,w0,w1,w2,w5,w3,w4],[w88,w0,w1,w22,w2,w5,w3,w4],[w88,w0,w1,w2,w5,w3,w6,w4],[w16,w88,w0,w1,w2,w5,w3,w4],[w12,w88,w0,w1,w2,w5,w3,w4],[w24,w0,w1,w22,w2,w27,w3,w4],[w24,w0,w1,w2,w27,w3,w6,w4],[w16,w24,w0,w1,w2,w27,w3,w4],[w24,w12,w0,w1,w2,w27,w3,w4],[w0,w1,w2,w27,w15,w3,w4],[w57,w0,w1,w2,w27,w3,w4],[w0,w120,w1,w22,w2,w5,w3,w4],[w0,w120,w1,w2,w5,w3,w6,w4],[w16,w0,w120,w1,w2,w5,w3,w4],[w12,w0,w120,w1,w2,w5,w3,w4],[w89,w0,w1,w22,w2,w5,w3,w4],[w89,w0,w1,w2,w5,w3,w6,w4],[w16,w89,w0,w1,w2,w5,w3,w4],[w12,w89,w0,w1,w2,w5,w3,w4],[w24,w0,w1,w22,w2,w5,w74,w4],[w24,w0,w1,w2,w104,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_13 : LevelN true s19_T 7 s19_d_7_13 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 699 [12818194908756963379,21223095563859557,4914330662177091587,7733516377354791,16157555552805157147,16358112038991311151,16410556166654115329,18303828659699625985,12906755675853546258,2190403214613296565,2188800416808855013,6167564606037369088,10914784859176081303,1275329035608206139,1907963871015067675,12734209585346510897,459371814165625744,10746559032864262,338529409045895963,2377970984880964638,10923293401425444897,3110645489387372571,801079888761184315,135312407224508446,12817278220178950974,2164998515592135136,1947356305389827040,6935086030118825984,229122721047601887,16581697363931948574,16070222661865086465,16358112038995518306,193702063837060609,16221404982589391331,16105578282819722097,12734209495038102352,114482504322988944,16905952155779602699,13105478205893279241,16190972953064505824,1468982113994489345,6209888526163097511,1804709223888915952,17329852789473599258,11751923072128808493,11752525396876244167,3312156134652033463,4774987842601218182,3310872032811241695,16093417902677980566,2159333432155986530,18212370173530398501,6004195540791709997,4139744254440469363,5995698699222010771,17884602656257039013,12734670383343433261,7258315742543770656,1127957440437707487,5065188580328934293,7258318754465927391,519685320103803177,4638952869072932977,8102082241679596051,18402516859826538801,484430132483597]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_14 : List (List Nat) := [[w0,w1,w2,w104,w5,w3,w4],[w24,w0,w1,w2,w15,w3,w4],[w24,w0,w1,w2,w5,w134,w3,w4],[w0,w1,w2,w5,w134,w3,w4],[w24,w55,w0,w2,w5,w3,w4],[w24,w376,w0,w1,w2,w5,w3,w4],[w377,w0,w1,w2,w5,w4],[w378,w0,w1,w2,w5,w3],[w0,w1,w379,w2,w5,w3],[w0,w1,w2,w5,w158,w3,w4],[w135,w0,w1,w2,w5,w14,w3,w4],[w135,w0,w1,w2,w5,w3,w13],[w0,w1,w2,w14,w3,w51,w13],[w0,w1,w2,w5,w380,w3,w4],[w0,w1,w2,w139,w3,w13],[w0,w1,w2,w5,w216,w3,w4],[w41,w0,w1,w2,w14,w3,w13],[w0,w1,w2,w5,w381,w3,w4],[w229,w0,w1,w2,w5,w3,w13],[w0,w1,w2,w230,w3,w13],[w0,w1,w217,w2,w5,w14,w3,w4],[w164,w0,w1,w2,w14,w3,w13],[w165,w0,w1,w2,w14,w3,w13],[w0,w166,w1,w2,w14,w3,w13],[w218,w0,w1,w2,w5,w14,w3,w4],[w68,w0,w1,w2,w14,w3,w13],[w0,w1,w14,w6,w26,w4],[w0,w1,w14,w3,w6,w13],[w0,w1,w2,w5,w382,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_14 : LevelN true s19_T 7 s19_d_7_14 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 849 [17519320941462901215,4135113087375881517,1961458868577589079,3691591784243484955,3311609037684863407,10914530353778996198,7371153660975211231,4072173955714563915,5971553322390445902,1982062837336511004,4042967697258541880,5420974041153894686,13258791609625233459,6565845700497916337,11385633251086326579,136161329082665445,3517276254262461360,8499018189385728,2175766678514872363,2306143936551392224,1907960637002090536,833168623458609921,3312296038851918091,17298386839196998423,7221009647436318509,122072189479355419,289389281585312846,3310673766651191040,3459665027232280647,4963911489803410275,6436226697634557956,3970892510904392569,16157555552805017886,3869536690053853519,6572356297201791712,2419552111632640,8192946781008436083,8277487472342140699,266471812949905413,3459661741078832718,3954243374340731615,10500442997250536192,12080625085971435803,3110645466568590097,1945585156243719227,3315775548498330848,4629771061664169987,289360675183002624,62544636681404420,12069649076816458675,7434865019668455195,3891429895928934451,7371018406736170523,12913192541229363275,1946037058376315700,21222786374764059,3689771030109347888,7039601324290081611,2162577427412299824,11766554752873259059,16069126187145039351,3995501010829047666,12818089402528019299,3315250617759610468,3696103995089105667,3615820893077566531,12818092470164009695,16479483589334807012,3717502903040678705,3581332786053527863,16118134534573536862,6931892926535300130,5634537703506109214,1242540216558498587,2821370498990698935,4263549007091548945]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_15 : List (List Nat) := [[w383,w0,w1,w2,w5,w3,w4],[w23,w0,w1,w2,w15,w3],[w0,w1,w2,w15,w136,w3,w4],[w133,w0,w1,w2,w15,w3,w4],[w0,w1,w2,w15,w117,w3,w4],[w118,w0,w1,w2,w15,w3,w4],[w93,w0,w1,w2,w15,w3],[w0,w1,w2,w90,w5,w3],[w0,w1,w159,w2,w5,w3,w6,w4],[w219,w0,w1,w2,w5,w3,w6,w4],[w111,w110,w0,w1,w2,w5,w3,w4],[w110,w0,w49,w1,w2,w5,w3,w4],[w25,w110,w0,w1,w2,w5,w3],[w0,w1,w2,w5,w220,w3,w4],[w110,w0,w1,w2,w5,w3,w13],[w0,w1,w221,w2,w5,w3,w6,w4],[w138,w0,w1,w2,w5,w3,w6,w4],[w55,w111,w0,w1,w2,w5,w3,w4],[w111,w0,w1,w2,w5,w3,w43],[w25,w111,w0,w1,w2,w5,w3],[w0,w1,w137,w2,w5,w3,w6,w4],[w222,w0,w1,w2,w5,w3,w6,w4],[w55,w0,w49,w1,w2,w5,w3,w4],[w0,w49,w1,w2,w5,w3,w43],[w25,w0,w49,w1,w2,w5,w3],[w0,w223,w1,w2,w5,w3,w6,w4],[w160,w0,w1,w2,w5,w3,w6,w4],[w25,w55,w0,w1,w2,w5,w3],[w0,w1,w2,w5,w224,w3,w4],[w55,w0,w1,w2,w5,w3,w13],[w0,w1,w2,w5,w3,w91],[w0,w1,w2,w92,w5,w3],[w0,w1,w2,w5,w384,w3,w4],[w231,w0,w1,w2,w5,w3,w13],[w385,w0,w1,w2,w5,w3,w4],[w0,w1,w232,w2,w5,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_15 : LevelN true s19_T 7 s19_d_7_15 := levelStep_fast (nl := 554) (nx := s19_x_6) (decHints s19_P 867 [9832861136907342369,4920247649497224537,10037269351101055880,16369210679882058571,16091974940296685553,7341745240494992946,3712986943300985678,207067923684470259,16389579202229448183,8277397944517733875,2158126604419160892,8277460181981519763,13345172329629954942,16083260760292374116,1454086547883048818,8083381351081407199,9430312323680510687,3639716907176112946,10600898162111099795,3783831845988434655,9430417945516258163,16090066568590089013,17579570192771314946,13309465885071845421,2157755622390806708,4818713260272574387,5649171027304062563,207098641261993571,10024560058954821114,7341745400403321630,9430359732414458862,7255959466623477638,3311347790868131316,7506922351927928712,16479432666078785013,3312259946182779696,801137889244274594,1274818908660566886,4832828213086733339,12950394347841028831,13133446783588086450,6925158833705579329,4842552900271125510,17846501843771328516,5433546227900991533,17883229533412797941,9430397513034242002,7963172575707527853,7366494148395677354,13419120825383758395,13020666333366368928,16097041522631959730,12281178604513917826,795916725094391350,17557180446816799546,7255882500809496877,72375598482363103,4797142064830164468,7686838481170285279,7366494148395677354,4200533588257778235,12876648074071154874,10583239166980829876,10672957459012333043,801137889280664287,808971225805753190,8816128272105775683,10583200423358896395,16479432666162323264,3311714590197150512,2177114844918112081,12317958460012193291,1983872062615915315,10583251903551340984,12876551891941299271,17528491625263923267,12972161446225148205,4842287980540637874,229109716988730868,7053962903441392351,10260156946715108126,4495633887722151523,17380199589171970527,5448847457471665197,1793324573332071198,8824900588735634321,12876839317748789530,3582124634356859826,4849016888652489140,1988650475142263604,3110645480267741863,4901046981159830587,440002680833065780,1199791248460640]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7 : List (List Nat) := ((((s19_d_7_0 ++ s19_d_7_1) ++ (s19_d_7_2 ++ s19_d_7_3)) ++ ((s19_d_7_4 ++ s19_d_7_5) ++ (s19_d_7_6 ++ s19_d_7_7))) ++ (((s19_d_7_8 ++ s19_d_7_9) ++ (s19_d_7_10 ++ s19_d_7_11)) ++ ((s19_d_7_12 ++ s19_d_7_13) ++ (s19_d_7_14 ++ s19_d_7_15))))
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_7_0 s19_l_7_1) (LevelN_append s19_l_7_2 s19_l_7_3)) (LevelN_append (LevelN_append s19_l_7_4 s19_l_7_5) (LevelN_append s19_l_7_6 s19_l_7_7))) (LevelN_append (LevelN_append (LevelN_append s19_l_7_8 s19_l_7_9) (LevelN_append s19_l_7_10 s19_l_7_11)) (LevelN_append (LevelN_append s19_l_7_12 s19_l_7_13) (LevelN_append s19_l_7_14 s19_l_7_15))))
def s19_x_7 := toC16 s19_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_7 : 655 = s19_d_7.length := by decide +kernel
def s19_d_8_0 : List (List Nat) := [[w17,w9,w1,w2,w5,w3,w4],[w17,w0,w1,w2,w5,w3,w4],[w11,w9,w0,w2,w5,w3,w4],[w11,w0,w1,w2,w5,w3,w4],[w9,w0,w1,w2,w18,w5,w3,w4],[w9,w0,w1,w18,w5,w3,w4],[w0,w1,w2,w18,w5,w3,w4],[w0,w1,w18,w5,w3,w4],[w386,w0,w1,w2,w5,w3,w4],[w29,w9,w0,w1,w2,w5,w3,w4],[w29,w9,w0,w1,w5,w3,w4],[w29,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_0 : LevelN true s19_T 8 s19_d_8_0 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 708 [16235494117072875793,15410426022840914031,8152325795665157697,1950357781805601185,1346922742407016849,9621340361764090155,12817391348013696389,2181958965243396063,17338328472226017569,1220492120556560769,2442215444533277199,1956570127556219170,10529991150032527874,2454808292097729458,1302123111085380881,17348394141444100626,1289293939935546480,1714491707490178321,7564128800012885249,1491836896992637713,6853916873212657173,2162260422674040307,1153453791228268316,9867419870150333742,9653288909183844833,16276277463458197985,16019356519331532609,16464530196830220768,1918838075000389121,1157451084887822497,6099380936402538512,6076570103227504549,4227255702228374612,12296158123188173482,840670792537254427,3475550457926236826,5837020483538858032,72340172838076833,4991471924749354405,219070702373020576,4086058935923985155,1232606477933686292,1806420303097171440,1241614236617601201,18308174483295382315,14636214869061133570,14636137030134915489,8165326421050046815,1270279175699155735,18126726109257126640,4473505668076540360,13113561135588442597,2168781296125346276,18211308809062580709,1004335793219691736,6871118771470328281,1612818532405288476,11411524769328087318,1517730872350885856,4973386991519404048,17502681332675896901,124435]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_1 : List (List Nat) := [[w9,w0,w1,w2,w8,w3,w4],[w0,w1,w2,w5,w8,w3,w4],[w0,w1,w2,w8,w3,w4],[w116,w0,w1,w2,w5,w3,w4],[w39,w9,w0,w1,w2,w3,w4],[w9,w0,w1,w2,w5,w3,w19,w4],[w9,w0,w1,w2,w5,w19,w4],[w0,w1,w2,w5,w3,w19,w4],[w0,w1,w2,w5,w19,w4],[w176,w0,w1,w2,w5,w3,w4],[w31,w9,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_1 : LevelN true s19_T 8 s19_d_8_1 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 754 [1769876299903357665,1274538318485917470,16569271971324419870,10322780112769916767,17429174993905864991,2180198546981052169,72344635311015904,77036255704055825,6126308369977377051,1946207806759654656,7999253984747783429,4555947406201913345,1230850332991375858,12817361019013754880,795169486077441021,12694287254664315056,17299693803417088002,1157442765544444281,5787218242268303376,3961673294122603604,15799823323348568560,15783602669657982171,5601831681543900063,16234366124449420001,17343671209895729009,3110598913159192915,16502594295164900017,5701536589518151181,16227015919497895966,17518462888298159697,7718640002110972321,4558172117272499311,16563699644487704087,4814593896949453817,1258185651469226334,12687020641188141915,4690811368219889174,4492306892864950319,14687347997239099218,6791735967716523279,2168588124918207201,135409186792824667,17578708339900093551,5778084585221865953,7421317420560802014,5836979886100465519,1228087491047784705,1159970549094486027,5814346475485025360,5012702480775332021,3317845653387063365,13015604183669607259,12733561674532603317,7735784140904128689,6561194079601908544,804749237915684363,12754476723518636347,5787218242268303376,12707773795742860555,793859881893408949,16203740932710886155,1256876897524714306,1232604700893646330,12759174596864642544,3103739566821024496,16203476675898063633,12961392760673394865,13066387144322433504,4688775850029354492,18126725936221065502,1842306576001536498,10034327507392929564,1008136834717573457,129987779726]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_2 : List (List Nat) := [[w31,w9,w0,w1,w2,w5,w4],[w31,w0,w1,w2,w5,w4],[w9,w0,w1,w2,w5,w3,w34],[w42,w9,w0,w1,w2,w5,w3],[w9,w0,w7,w2,w5,w3,w4],[w9,w1,w7,w2,w5,w3,w4],[w9,w0,w1,w2,w5,w14,w3,w4],[w46,w9,w0,w1,w2,w5,w3,w4],[w9,w0,w1,w22,w2,w5,w3,w4],[w9,w0,w1,w2,w5,w3,w6,w4],[w16,w9,w0,w1,w2,w5,w3,w4],[w12,w9,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_2 : LevelN true s19_T 8 s19_d_8_2 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 809 [2026146909759037937,4746985382162850015,2169361944603189534,2170558007105617039,2169574894996644848,2164513837927229940,1517730872386519524,6076569827148828688,5238601379422163024,3323340824511969200,7358351894180337173,16245592292983767521,16203805353605792497,16502031351075782939,1007064556425190925,3104125716229383183,1289223571177886177,6565711760716600622,4540158358662815071,11496315529193004568,1004831162664833310,17356660818052177695,7932511159836548612,14848949750797007344,9155248972665745378,2181958965178458013,5860620111937098274,6130895893606520085,9405994700542907729,9811235309533431848,18419651067582097538,2181958965262343946,17294305738606277088,11649124490408558640,6557241186299469569,13020019085284475215,9621101677060898308,16080929305676235183,4249638878753522433,14250546229295389696,2382693405310785349,6556309543475250450,11561268308712103115,1945580259100815523,7349930668494356507,15487893098113747718,8579568465013965003,2067627346780357087,3998275328374437835,4125088319773733023,13371680655226388371,17921144465312344516,2387190329145089958,12640193140432274821,6686510419144391863,11298347414718827278,8579094506272326111,11592044964605502559,10607506895287559164,2157674857815391295,80486045020385776,16203752589910675935,1005627297448814191,17663435570369503103,12629238906769191197,12614051264998397682,5724389521331624696,5381692276979001074,17541929963626362308,1306344298248388893,14686552779880355973,18112709992056552624,8632173041451844111,4197334623222433523,11064796662708907923,10037185523726326859,12898836140421853085,13337956882481005036,1250753615526764021,12610975180358226465,2109309449516286412,6893505108722978780,17434629712996415355,13092172197516202207,17754895133569552832,1007100833525616397,17423496551175495151,2061595426023218394]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_3 : List (List Nat) := [[w9,w0,w1,w2,w5,w3,w26,w4],[w36,w9,w0,w1,w2,w5,w3,w4],[w9,w0,w1,w2,w5,w3,w13],[w23,w9,w0,w1,w2,w5,w3],[w17,w0,w7,w2,w5,w3,w4],[w11,w1,w7,w2,w5,w3,w4],[w0,w7,w2,w5,w27,w3,w4],[w24,w0,w7,w2,w5,w3,w4],[w0,w1,w30,w7,w2,w5,w3,w4],[w0,w1,w30,w7,w5,w3,w4],[w0,w1,w30,w5,w3,w4],[w0,w1,w2,w387,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_3 : LevelN true s19_T 8 s19_d_8_3 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 655 [17294303836026123232,10380246324872937536,3675230937222746137,1432245059192584960,10011703149394395666,4415414402334127,1821079070448926748,1306344097424541369,14749788103405951109,230774596201349121,12684000223337641392,43066456085139889,11166077739998411643,1085138839929995292,2162641515328857630,3594020896745986843,12682893200082209135,16591080177933812,136742617338935744,2157294843689550910,4620209296117051522,16183952443973836352,16151860996854595425,207411165297488305,2157540747414205214,297765277066489824,3089755084979101982,3456215708545723873,2181958965020013812,4490756103921083682,17667372850423696984,16464599366946045794,612921114210893953,1983865453695854686,16725816958599137307,16083231620326168561,5037414756174939185,9245977996195534110,18304129740564661640,9225653639454918658,16176938659755851803,3593634951210409457,9080632397924458312,2486635916083531252,209461455568642337,10600905839288165051,3593796765756959931,16069453913606223658,12836243907653282865,2162403086017111477,16430290307636125627,9376072623542378497,17483851105455578754,16121519002298212420,16304189468189803329,17744709327383551745,4747422883639358493,9079862001721229791,2603115899762377188,9259542121628689956,3343006854574666214,2197862042934395359,3020302309006410370,12881453751321342386,3261132844036624929,3110617536307376681,8128431026]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_4 : List (List Nat) := [[w20,w0,w1,w7,w2,w5,w3,w4],[w20,w0,w1,w7,w5,w3,w4],[w20,w0,w1,w2,w5,w3,w4],[w20,w0,w1,w5,w3,w4],[w0,w1,w40,w7,w2,w3,w4],[w0,w1,w2,w5,w83,w3,w4],[w10,w0,w1,w7,w2,w3,w4],[w10,w0,w1,w2,w5,w3,w4],[w10,w0,w1,w2,w3,w4],[w0,w1,w32,w7,w2,w5,w3,w4],[w0,w1,w32,w7,w2,w5,w4],[w0,w1,w32,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_4 : LevelN true s19_T 8 s19_d_8_4 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 838 [16150597362556146209,2180522116520997569,16121514675233219202,368714774144231985,2460405707370017570,17428969392468796596,5139134304576724827,11753816815348875294,17965386151383654514,18313925398205801757,16069449198317611010,3594669777154354257,2161536364887036383,7274472454171517446,12079184689706295330,11790909955289221255,4299154926604000170,2639815284112466618,4774451406235118242,578721384896168098,11793418527458199560,3506698456140522410,4767697047015075888,11869863788842453130,4774451406235140612,218433412514973698,13003286319489567491,9231957435466523704,3161673113374982786,17518479465862340082,2172531481495389469,9664148785753874283,11969989644170248674,6792976101841527263,16167503208749490146,17924091389522945825,152640042940464999,801123491429516530,3108525745591513567,9359076251730127650,2892082825216007808,14059659873523073790,2157314240235782623,2172267600148554453,2173478584879413631,13194979006725168628,16292622557362649791,8078052042422098689,12685242680191525024,3098523838530455808,2306408168961585195,577025909903728642,578721384717910024,17298169896465530888,5458125382467313607,1268694684855275,468902037137228255,2328007739715744798,9358207904584859650,17585291964952207113,9367724848269281309,577096554603758146,1146199056289630216,16999753313208049141,16290102765779938116,12838670175020603476,2441156796377594800,2756730544760954434,3326047971967116082,12980090194188840748,16153383948800437287,2443209387001650755,5703860755032827944,617520006030029514,2828787472343884830,7052357615503667998,9169859180095348262,4746832116995857965,162765006195449886,9259541702664929794,12916379848963817600,10511191219121926216,12]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_5 : List (List Nat) := [[w0,w1,w2,w5,w3,w388,w4],[w21,w0,w1,w7,w2,w5,w3,w4],[w21,w0,w1,w7,w2,w5,w4],[w21,w0,w1,w2,w5,w3,w4],[w21,w0,w1,w2,w5,w4],[w0,w1,w44,w7,w2,w5,w3],[w35,w0,w1,w7,w2,w5,w3],[w0,w1,w7,w2,w5,w14,w3,w4],[w46,w0,w1,w7,w2,w5,w3,w4],[w0,w1,w7,w22,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w3,w6,w4],[w16,w0,w1,w7,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_5 : LevelN true s19_T 8 s19_d_8_5 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 901 [16149488811313749986,3037434025240289457,2428036182207992287,1049865517251306011,12835787503778705982,1419244296831968179,2160524005241016610,2442114410382446585,6582892560785104424,2787766605507231522,4963673718466903810,1881926344576868955,4468874710383197631,17953651737187197412,16103216362731559453,3450463346591926433,13788652267242422912,16286738029024845347,16332286585982803713,2497841877645967169,12817966591683477984,13189795025858923408,7713288522751937440,12732714850629389835,4774521507327160498,2453066663775568386,9226609550998643748,6582864110927524024,6582931914908610736,483486509392658612,1012002657151268276,6560437385140679714,2324057178195585803,9233544856413152296,13411139700081590400,11664159226369622107,431826744427541516,2603898646640992744,17704250349323412523,135807229661189149,12817978945050272223,16150730654187968504,14986853255716937201,4878034045191200256,215653959162126366,2172531772313954344,2157262027506274783,8871573885015941782,2157402201166352863,16117512230632694442,6364677131307189169,7629544102721288,3422536833779331824,17703653640426397738,28717368075139613,12716790891839228848,17491982669284646139,1471670212384382900,8246689535049093410,13596894744456200963,754297981002072779,17806652384938231610,13019912800628322331,13487418917056307300,5980621696535260928,12847557163233914636,9187549229613446911,16081143121770126833,8914720410268581553,17526428512211550119,3188128384357728103,16110977518959266713,13495993599022907041,13524804320515305659,13478830286301802507,17478378601147317060,8139745341321740045,3593664694173439535,12069420362463783922,17526709987305673183,3823301125712502647,17945450179452312767,11699258869063564317,2157906047344989426,10325459717132602362,16072833302552849648,2157423166746392513,12442526283642146716,7844177596665086431,4015932721068119148,13527474908131960610,14178734263355842032,13888877984177014470,9165702597485202416,7052482701502675890,16080135432317301564,2157428273559056529,14306612186859637562,3179184524428097130,30531500]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_6 : List (List Nat) := [[w12,w0,w1,w7,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w3,w26,w4],[w36,w0,w1,w7,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w3,w13],[w23,w0,w1,w7,w2,w5,w3],[w9,w0,w1,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w3,w4],[w0,w1,w2,w389,w5,w3,w4],[w390,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w84,w3,w4],[w108,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_6 : LevelN true s19_T 8 s19_d_8_6 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 788 [2475733813641417249,5705035077305874729,14176129872628408076,9218602329389876934,16071092803885341680,12065215829958849585,10732981158588928479,3184486801645335007,14958056027237321625,13021704988196648112,17784482231231427275,4468153665469590652,12683033776686663045,11025291832664785329,147250104312573963,8863184444379499275,13100826309068386427,3170542735652009211,1306403186421924544,484463661076273285,786918687095659,21380814818690756,6349494932907687987,5406970522635964443,3209973553109336203,16082882473611887296,16081793182060643169,16193006864703358593,2158545700439062193,10312683163205415069,7812895171416948737,267647649145151518,5391335437273923643,16096287143755792414,1945661094435359553,3459240018742272027,982311776182637023,9003207887089209150,1805839096060187104,2167109935147611934,2166846095304497947,1237103081327669657,1001209782458202939,16149417661232565022,2387239997105315399,5841486617849700641,6365935208361384024,2482122185672978984,2457602341459860251,4261129434556392089,16157546239009927739,9079789204535573425,11608610372958294500,1157442765409722647,614638577691297952,16866288502252767240,11104645960930159105,3144554579125910186,4842634053803518890,12759033211788559073,3104019804802717969,71635724654023345,9312951671581772266,1225278238838816784,72340173274288560,180619558376210560,8277757404507047963,14780246430918406304,8362609382344479199,795322944443597023,12694242930601820336,3320406428610518851,12795009214919087896,12766318121121812752,14924366283469684243,136424055100022265,124030]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_7 : List (List Nat) := [[w0,w1,w2,w5,w3,w391,w4],[w177,w0,w1,w2,w5,w3,w4],[w17,w11,w0,w2,w5,w3,w4],[w17,w11,w1,w2,w5,w3,w4],[w17,w0,w1,w2,w5,w14,w3,w4],[w46,w17,w0,w1,w2,w5,w3,w4],[w17,w0,w1,w22,w2,w5,w3,w4],[w17,w0,w1,w2,w5,w3,w6,w4],[w16,w17,w0,w1,w2,w5,w3,w4],[w12,w17,w0,w1,w2,w5,w3,w4],[w17,w0,w1,w2,w5,w3,w26,w4],[w36,w17,w0,w1,w2,w5,w3,w4],[w17,w0,w1,w2,w5,w3,w13],[w23,w17,w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_7 : LevelN true s19_T 8 s19_d_8_7 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 853 [797419712844726657,112784711802227473,830926777789480961,9259550988925733768,824363290143535584,1948654427889687370,797441561512840715,4254541599948356398,1274924490059514593,12770819521031246187,1146171594464373522,801150217005783808,2382932742635208734,16290256595556102367,2160830331649842717,9592183284251856734,1736164122521701877,5931822454381484056,16207982622474916434,16113349471556852977,8205591815120636641,14920900561874234016,409880343086800926,22520274819769931,4415676514957400,2161640882913010143,2161094570348970238,8393720478936719135,5846254041468764273,12966391071569347976,722579269833477583,12707754188056786698,13038447591526631012,536416500109856783,17544519427951366395,5445046259076283677,2148143352549034854,13814888966701256626,18117732768096975631,12747385646003978491,2160284985893827663,12284781032526302591,834025877952126775,1880991823378192651,18218386936196701680,17663436107795976002,16108234434540515101,15923563879420788193,2157469541401222926,3314633794859692063,4684552499460045568,8175296096141965252,9822669719007686659,18090875053084229557,12920769457445913853,10613011599733533307,3816190139105348363,13754520607166685663,13337762337660977647,9588762915059568645,12744149203798580312,572451746018512831,4237866487273662252,9159560119867977913,14969349138009774320,3312119211452542461,1946405725494095232,1376289551127485184,12703247178409226416,16106425877962771975,18113528265697071073,13835216582519943647,10490146305175772173,9588762915328004096,995222718001445720,217775733832401920,11025005449246867483,994717034644746315,121702949220573404,5404326905831758638,71197363094094512,14340270101903571664,16609118567399911,16430259420895904688,16148507503117094401,16074470788149019058,3311274782828132337,123008]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_8 : List (List Nat) := [[w0,w1,w2,w392,w5,w3,w4],[w393,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w75,w3,w4],[w119,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w394,w4],[w178,w0,w1,w2,w5,w3,w4],[w11,w0,w2,w5,w27,w3,w4],[w24,w11,w0,w2,w5,w3,w4],[w11,w0,w1,w2,w5,w14,w3,w4],[w46,w11,w0,w1,w2,w5,w3,w4],[w11,w0,w1,w22,w2,w5,w3,w4],[w11,w0,w1,w2,w5,w3,w6,w4],[w16,w11,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_8 : LevelN true s19_T 8 s19_d_8_8 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 874 [8800730911003516965,6135068330028965922,361829577738528090,1994709953046463813,11100153352124250794,3472340882796815290,12871891565079167808,2459161737134481441,12836017786436336425,2206781293717234611,144770717255233184,12691736395826463234,5787215689748185633,5886227918770689285,11560916663005106256,18231380258047328991,12725167184337494061,193702078824057600,2461823186952643643,4262976046113096231,16502594363858821810,85004355788210191,15280137534079832799,18248831189904081119,144750989303665677,802362778352492722,5787218242305147433,798703617345671349,8277810021522494553,3317778853856852491,7728294656010488603,3101637837316039744,11705509513096014603,2457595543060378146,16301661424820924939,4746989582895960143,2164909820148472667,12706063801943873672,9339908196330176513,3311010900177838104,5900948261775269697,5900982701162815573,3337538637043290549,16508839782308134481,8155438726095196594,5337574323021943519,17617524238573322463,12065952982674437133,12250356251390343840,217773993482977954,9592106533011868518,16123218649779273861,18145018372890037522,3310184071249850669,4627210335705951250,24916110862321415,14189729866876764172,1977256877462931656,16162123850915519232,3386720329441214664,2597529643443616693,12695070632748466700,7371144303818506975,2440101965996232523,1359951900485387553,3310356884098199027,13889102078751727426,17009044711245876302,5720405106356980748,206945313098764540,16080396088841940476,9380422060823815970,14769043777879696564,16087189861653078495,2512939520280254482,10533340011717116099,2512727266866897631,15042248305084083707,2512881344576355291,3983227399105464527,17297213843152445730,14466812082337350445,8838256136259944264,12734263378500922867,16072205842705173392,3311573852640638433,18149156719607078801,4909]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_9 : List (List Nat) := [[w12,w11,w0,w1,w2,w5,w3,w4],[w11,w0,w1,w2,w5,w3,w26,w4],[w36,w11,w0,w1,w2,w5,w3,w4],[w11,w0,w1,w2,w5,w3,w13],[w23,w11,w0,w1,w2,w5,w3],[w62,w0,w1,w2,w5,w3,w4],[w0,w1,w161,w2,w5,w3,w4],[w395,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w396,w3,w4],[w0,w1,w2,w5,w3,w397,w4],[w66,w0,w1,w52,w5,w3,w4],[w66,w0,w1,w2,w5,w28,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_9 : LevelN true s19_T 8 s19_d_8_9 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 774 [2387571446160668969,3665656386674001170,13783487403908665026,3311125009201689281,5445046258946465760,2158788946649107302,17009147111445553070,4840805288818764812,6558136123465741023,795730556147662875,4828433985525784617,2162310647667951536,17952156316191393157,3310356982120854317,10106606343260471395,2452501644367271052,14353780206500909601,16161388006959136974,835701061308493874,16104314473548415152,13626114124466722,481885276864622688,16162014643408077568,3313470653326029215,4468108234693000642,9080295063623428292,290004996039377380,288232243927385600,3311872917486044160,8205649977854320594,1952054600441860471,10453148412402536753,8205905291194885046,11666326782649790839,218960174617210375,1261315832443842147,72470393933795624,2199859290026934529,16662870412149404383,10605405960988489604,7185097430818980280,17319447680721794603,5931541864886215469,1969568723913044242,7112937985067234709,80630560574387755,5788601554965692673,7052811237084976174,8606509734102458414,1945855961897963537,288353652213940481,16591331964263616576,3498858993304694385,6598852031622262875,13126695174703635211,12762766023563033442,10426132965014704918,5094751947180280593,815353891292196363,13164831708616793704,3343554050592387504,3126261457183274843,3310759736639976374,16246579394333669299,2442743210074840677,16574062595232114270,1274802033807855889,3319737951777632562,79501769367749138,164888949296]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_10 : List (List Nat) := [[w80,w66,w0,w1,w2,w5,w3,w4],[w53,w66,w0,w1,w5,w3,w4],[w24,w66,w0,w1,w2,w5,w3,w4],[w66,w0,w81,w1,w2,w5,w3,w4],[w36,w66,w0,w1,w2,w5,w3,w4],[w23,w66,w0,w1,w2,w5,w3],[w62,w0,w1,w52,w5,w3,w4],[w47,w0,w1,w2,w52,w5,w3,w4],[w0,w1,w52,w58,w5,w3,w4],[w63,w0,w1,w52,w5,w3,w4],[w0,w167,w1,w2,w5,w3,w4],[w398,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w52,w5,w3,w51,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_10 : LevelN true s19_T 8 s19_d_8_10 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 852 [3057979473832107794,1459841800868995111,10451605758940286993,8493807730939740481,8606425207738130288,8824525181889939978,136970599754033031,5901407549084788318,1688938225774575735,3484378769625448738,613384518585566816,4847760076969803861,322412306636070942,398667043919835871,149201411034364222,6918705538007228480,3997294331169095782,4616789363953068891,3694750496330524420,12912295122231832048,13022601474768329617,217075344577181880,19812882883240755,7369685473433764868,7876621689990571590,2162684833105845094,136801254411265542,8588417671358590470,1157754371208970519,1614225419603633758,7385376063238562306,1244792299794391074,1171744187803435265,2387436823930605584,4785083730895121,17591698037534171168,12295292588281443853,11937535870630759073,10446849230111799162,16862579155737616810,5072179494301771363,8161330697961149159,16599713484720629511,11574284469541709057,208887426222301344,2675796929318834662,144680345676685314,5861733592808415746,13084394345628546421,13054618883201783120,2185141167188497747,741867586364375200,2415942750013273214,9259885134799730722,4290110206481275784,155412136270201528,9368052382530929314,722238414443285022,136372471389108794,37582407504838148,10511585865984393280,180746714834602763,5047959039330353800,73811680]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_11 : List (List Nat) := [[w0,w1,w52,w5,w14,w3,w4],[w46,w0,w1,w52,w5,w3,w4],[w0,w1,w2,w5,w399,w3,w4],[w400,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w401,w4],[w402,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w403,w52,w5,w3],[w404,w0,w1,w2,w52,w5,w3],[w0,w1,w2,w52,w5,w3,w13],[w23,w0,w1,w2,w52,w5,w3],[w0,w1,w162,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_11 : LevelN true s19_T 8 s19_d_8_11 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 804 [11649301102774940128,11664356710124236298,12820089706329137198,2207249915932949153,16154420073919326883,3359692345411854433,16647398991916841574,16174521795196122882,12690695014599106149,16575114701665181857,431819886048976385,16304207069771071978,11681956866349200002,16328119848603377314,4268043084004978865,136017433964192434,578718056930505243,10385900730915101445,12698808447903924400,2314885646288859138,2314885530850041898,4195730464584895136,18312167415345973818,17461051738365749765,16178106281022878765,801256601169174177,151752540564430894,16191015859069922802,3110617536307376673,5816692979901969330,1921472113911314443,1949507992465487627,12875987806650937890,12826817584351544240,12250506926124741152,12721263636975918595,4224581649954978308,3675834626456205882,2478706450858384907,157070367009940198,12277554370805891810,4890956914196376070,2459847342881252163,6946304534995927587,7341481341518733902,2767145509778253478,3612452196195396198,3341704346409775650,4498498333118981600,1948341425597867616,6944553923990631136,7362025733682250463,451316401192329696,16070163137814573115,6945078615204064066,18304317762841011712,12697395574656599040,1432197458869038593,725791003605733761,1157442765409226753,16772581433542961169,9347353264263800952,13297045143912898440,268012018265196928,217028521233103418,267376668148]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_12 : List (List Nat) := [[w0,w405,w1,w2,w5,w3,w4],[w0,w1,w2,w52,w5,w3,w4],[w0,w1,w2,w5,w406,w3,w4],[w407,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w408,w4],[w409,w0,w1,w2,w5,w3,w4],[w62,w82,w0,w1,w5,w3,w4],[w62,w0,w1,w2,w5,w28,w3,w4],[w62,w0,w1,w2,w5,w3,w50,w4],[w62,w0,w64,w1,w5,w3,w4],[w62,w53,w0,w1,w5,w3,w4],[w24,w62,w0,w1,w2,w5,w3,w4],[w41,w62,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_12 : LevelN true s19_T 8 s19_d_8_12 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 860 [11624095276606760305,1225261677444923649,6126332929965184849,6031891468427809205,5777654694076921131,16187243983408242830,1362077096693800519,8609324610050200082,8176037071421629010,2428005494613927847,13131154175373812265,3342198944149190242,1224997382337404512,79665190965149968,288301475040395521,4629771353967579200,1959806568001871936,216473651630023594,3509160874952635139,3693994217001139017,1374056473177898516,12766319222075755289,16149521924192549650,217028108748865602,3544791683356835892,1804660368036532529,4846799689015726263,815353891292196363,12253074178158304840,838695007563196171,3508780063798637358,3317816679730524980,16229577961658583867,1238801171277222275,3110598913010241969,16862319315401118385,837284581866151489,17804732685571277854,16213769003292144429,16257555049628507748,3342198819648446057,1160557617174617696,2599723857716650267,153931770177331681,2766374704344311591,1204995479658627345,2166866121421877785,8246128498713956626,8243347704925782026,11568200022954570782,8248094660159867392,16185508762846093431,16870027006503296613,12153710674669356273,3035965349219540648,12541019346117818282,4613381731752861798,5791421172441764966,2157722869043472,4818715606589506307,4846348195321958540,17582358257366736451,5102906563167533,9584863286204070567,16153929225212256344,122951]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_13 : List (List Nat) := [[w62,w0,w1,w2,w5,w3,w13],[w23,w62,w0,w1,w2,w5,w3],[w0,w1,w410,w2,w5,w3,w4],[w411,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w412,w3,w4],[w0,w1,w2,w5,w3,w413,w4],[w82,w71,w0,w1,w2,w5,w3,w4],[w82,w0,w1,w58,w5,w3,w4],[w72,w82,w0,w1,w2,w5,w3,w4],[w82,w0,w1,w5,w14,w3,w4],[w36,w82,w0,w1,w2,w5,w3,w4],[w23,w82,w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_13 : LevelN true s19_T 8 s19_d_8_13 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 796 [6918459501691536998,3689603695549460576,16169659215087285044,6935615858196637281,4475288324956254,4270612787805577987,2189952302880654404,1963008566350995940,235387040969016372,289389287277880862,447615868946351110,1739095515237201462,144680345225271330,6805473805598137954,13297045143699358136,8337899463087188352,16290960625526497438,5787606344726901073,4281046725924559701,6031363761546931046,2314885874387658018,7342308257361421856,6930584493660075806,153159778898550814,2189314577033863707,2163985152958398951,10264186747943285222,795167214545165056,13126694073721749680,12826816780892642915,2957495585157984800,16190452883905781346,8583412337622911826,12733561674536052587,6570301815461568689,13126694073720006519,1225544325000982819,1230648357240242690,7354958802742571024,8824625353546863124,16185511768263980334,16174521821226445330,16619589532016189029,321886315457420801,4693339533902697183,9583737403395779184,290775795262046296,8824590182528581636,15345859288079495214,16148396907791084407,2189840824364179042,11747048090835617655,651169283767133859,15668529786397047,10497892601020311104,5406765523846738096,13122929676527874048,4964759020758260579,6946345468085810315,6586058941099547422,7340973144940754534,16162962105459697158,1]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_14 : List (List Nat) := [[w38,w0,w1,w2,w28,w3,w4],[w71,w0,w1,w2,w5,w28,w3,w4],[w47,w0,w1,w2,w5,w28,w3,w4],[w0,w1,w2,w58,w5,w28,w3,w4],[w63,w0,w1,w2,w5,w28,w3,w4],[w0,w1,w2,w28,w27,w3,w4],[w0,w76,w1,w2,w5,w3,w4],[w85,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w28,w3,w51,w4],[w72,w0,w1,w2,w5,w28,w3,w4],[w0,w1,w414,w2,w5,w28,w3,w4],[w233,w0,w1,w2,w5,w28,w3,w4],[w233,w0,w1,w2,w5,w3,w4],[w0,w1,w22,w2,w5,w28,w3,w4],[w0,w1,w2,w5,w28,w3,w6,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_14 : LevelN true s19_T 8 s19_d_8_14 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 932 [3102447215395802651,2315378378059922913,3310799794307719198,2442170553802612533,12903675018538509406,1446801268978856193,9570153806303761,2634802113574806064,13046348888334733604,2599722758268719131,153122529351901665,10426554421606505216,4631635699689333796,7784160081315072,9376532384496682011,4625251656228094848,12682611540791267430,5971496520504078449,2162974675447343943,12080765836450782981,1985531512378896864,5764709640445104142,16110833810396814080,2183211040138721874,16491624387333713920,2675790953911624017,144680337589535234,1970137208498283010,13084394344636608597,13054575589931439440,6364394613493708114,16128848157376139349,16086966582998072914,1005567173882410320,1955039530567393109,1983704289440309784,10991047575812446216,9378811656620704696,2314885530818453538,16077295313360521248,3311098861605220706,2404361331940648006,6575325826945187873,121600783569253120,3311281569067434011,18086977148715606,1960248929901682240,17314415468559801088,9621234725532231213,795890151225229376,2315450202968834121,1950088471530364958,322987327782337059,6567092820000580128,2440970452913775794,5422865505930248626,9620734829797955,2644231112993530416,11936687123700621899,11647330882119116968,13419506064986642971,3036167228337302434,11694481205162541570,5405639173809905312,3473123049168581098,3689102163358851390,18253897676982534208,1959934649644015463,8318625370016505651,7124560667439428131,17650789898073097017,10606862426666411943,7257932380075061433,1302441020737402038,17834225034934431218,8301264421445894445,3581262559716457082,13127422314689016603,12840512622042689011,4561938841173538404,82113715]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_15 : List (List Nat) := [[w16,w0,w1,w2,w5,w28,w3,w4],[w12,w0,w1,w2,w5,w28,w3,w4],[w0,w1,w2,w5,w415,w28,w3,w4],[w0,w1,w2,w5,w3,w416,w4],[w86,w0,w1,w2,w5,w28,w3,w4],[w86,w0,w1,w2,w5,w3,w4],[w0,w1,w109,w2,w5,w3,w4],[w0,w87,w1,w2,w5,w3,w4],[w0,w1,w2,w417,w5,w3,w4],[w0,w1,w2,w5,w3,w418,w4],[w419,w0,w1,w2,w5,w3,w4],[w38,w24,w0,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_15 : LevelN true s19_T 8 s19_d_8_15 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 821 [1959940168764887585,12917136761932707511,5971547930738242374,17371192393429344059,3310958985274930733,10426034007506629445,3676133642453345867,4118860963373593371,3693878871410434783,16085823087650886367,5056964119481348194,10512339611049764775,158950582331706123,2471915316101361954,1946033546198921216,4013870599123108353,8874257903396266532,2675666725386976803,8224261342897244206,144711171523697570,3108524009921229374,12817263994376757938,2529633326886417206,17486789349163561,11974494313129181728,7720774920277336171,800270409604183730,8121410150504026297,12732151921773689355,12948044788242518198,12826818746151645872,2453091853212328741,801084037998686811,12696498029486792880,16191385371502753200,16192047804600485554,2889930049347171761,1153203048572682673,16719587301617831952,9833862871507699576,10989267446871369755,13297317029599714953,268011643796685747,8277360126205288222,1289293939923693042,1518083688522392859,1157442765409226768,5787606511700505873,4276543126297189202,10254764880765342389,3311679404298334688,2181958965136645991,1702837439607931137,72340172838107675,1864642367204229866,11574991803572677137,12950850186248886811,9080305968287984547,72340172838093620,12794921915312573201,12695096966695194801,819101026919910224,6572054464274937646,12732251307306574004,12948658929747755185,1746855355099427504,1635113501931803921,1418962716881260721,792829111125935358,16437587798271213598,2164898841462169777,3970476083048928,1016406279127597184,17974674834473455584,103678142818093]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_16 : List (List Nat) := [[w38,w0,w1,w22,w2,w5,w3,w4],[w38,w0,w1,w2,w5,w3,w6,w4],[w16,w38,w0,w1,w2,w5,w3,w4],[w38,w12,w0,w1,w2,w5,w3,w4],[w47,w0,w1,w2,w5,w3,w4],[w0,w1,w163,w2,w5,w3,w4],[w420,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w421,w5,w3,w4],[w0,w1,w2,w5,w225,w3,w4],[w71,w0,w1,w2,w5,w50,w4],[w71,w0,w64,w1,w2,w5,w3,w4],[w24,w71,w0,w1,w2,w5,w3,w4],[w41,w71,w0,w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_16 : LevelN true s19_T 8 s19_d_8_16 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 918 [3312906630650404659,12067115036578378055,5445046258950659962,3685402392328751974,3682593775990030400,12917222795514770143,5905876368426929655,8463071901507482335,1804548802572318634,13142823333216821267,16082937092968210228,3581236357542185330,3696081168456692507,3969720077939061572,306264707893233408,3777170106584603443,7434867455533383379,10426036771742513831,17524426638686381643,1373651320403371821,12462430900026816912,10616442238335939295,81650516852542219,5423233021986943044,13199473484690748227,1231753299728053731,1635117925597320981,3103737960593955601,2168933030786110385,290775876866424896,4620290676680045316,1261315832446992491,11025094466605682984,9448140358509762960,16760571427864895278,9807581642595207233,11067682472043425272,229749013617542072,589395415298621929,11029637803538289728,6126332930015516505,5959717320419873205,72340174181568827,6125710529036030441,2202788349852597909,4702073106420634084,3565181270996621841,11935716194684889393,10512561052069701032,11867524047693802137,8753195694760305082,12878785005160737433,2203178530142501794,1225278238838817025,115282252732109232,9534190797071597569,3676067632574465104,3755608701264147203,108895061240375619,4272105945755652931,689401022068241075,2202967062612608745,16285682564698053089,4468100924910493185,10629303280826597858,4469728576963834000,4746866438132811364,289360712945078752,361774707278189918,13330707879734419865,3312473410491158704,1945584950054291687,17944995154733687808,13373722815258908717,792827095719873280,353821645830404496,266319695614]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_17 : List (List Nat) := [[w71,w0,w1,w2,w5,w3,w13],[w23,w71,w0,w1,w2,w5,w3],[w47,w0,w1,w2,w5,w50,w4],[w0,w1,w2,w58,w5,w3,w50,w4],[w0,w1,w2,w5,w50,w51,w4],[w72,w0,w1,w2,w5,w50,w4],[w0,w422,w1,w2,w5,w3,w4],[w423,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w14,w3,w50,w4],[w424,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w50,w26,w4],[w36,w0,w1,w2,w5,w50,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_17 : LevelN true s19_T 8 s19_d_8_17 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 797 [14645692249172788,16083253327918543716,3746996752696426882,289389281593213619,289356552010416974,3473172790146761790,4878557506180231278,16430327984248077124,3775142517566530611,16148505575778444356,4629700709881757764,3467261758790452192,10453143773559494960,6773943364436962201,16293532942368629250,288813186065513985,8822560845411386446,9430261164223831562,6773946555132027526,797341203745367044,16191860808524804366,6776613459624397648,3390659999207305700,3356836165453918386,3310196923177154961,13091411722198182264,136234647727132848,10526331801727666955,2314885540247605781,5900280669433626656,13066355508872829527,6437074482207480145,12949347241640547643,16167448450178952787,313944953907623345,9274513296357109771,9847252673232447777,13301411772524247160,13270844454761759104,144680345678652035,9275700029142606002,2181343867539939374,3167367890776240,3458817358564434209,410675334392449651,613298287371026864,3069253655825419152,5405243912653251074,12152303514510925926,1993585700072727976,11725750170969750138,155975216311548459,730905075281703426,12703250519895704042,3509160641796202148,11385296718677422851,49734269774379417,25700014327073694,3869536689436418224,800245501114653451,1953167006308604171,3356836151052798731,137651780760177041,13321659842822773150,12803796084399803136,193562868297904]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_18 : List (List Nat) := [[w226,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w50,w13],[w23,w0,w1,w2,w5,w3,w50],[w0,w1,w112,w2,w5,w3,w4],[w0,w425,w1,w2,w5,w3,w4],[w0,w1,w2,w426,w5,w3,w4],[w0,w1,w2,w5,w427,w3,w4],[w0,w1,w2,w5,w3,w50,w4],[w47,w80,w0,w1,w2,w5,w4],[w47,w53,w0,w1,w2,w5,w3,w4],[w47,w24,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_18 : LevelN true s19_T 8 s19_d_8_18 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 824 [9259488910921769392,1946155856104026192,12694244029576056331,153157709680622338,832605188757594146,6570946139275059211,16098994286379414963,4314460746812361346,2175239204906295264,16156016442496516192,16068845325885571508,12923976791884827266,4848089999220951813,16610634418729099,3530787180653511600,122969588219535390,1734309238307560192,1157442765450711689,6809742807570321419,9832457546739974879,10124900689667193000,10999180865200293915,3310211158738961336,2181343867539839960,4677038739131773104,1322108139351575364,797154795219915089,6150324246817079553,817774646601784151,4274678194020652325,12817330648002135013,49733239965790389,1878354267207677006,12768040821068566945,12152299689757381392,1361225130121115813,16882482843445488145,13414668699205018034,3727339619511674784,12901479513434819339,1157707747711520784,4515770232019721,5782626320668164353,4629712558818087044,11778525147370303552,12686944007229583539,1947441829812122080,13165064164608094731,2381050378641913522,16794460813940302113,2997439780326871570,2460973007569956389,2997439779969387047,16796619975613882907,10489923855411460897,1183901419822023391,1000290118718822734,3310217543305782494,12058534255936995832,318945987125370,1005429238250675716,4468764917163622454,6125178107137638737,3770929850130908420,16429161127916932596,13330754965459771921,639583578493063344]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_19 : List (List Nat) := [[w47,w0,w81,w1,w2,w5,w4],[w47,w41,w0,w1,w2,w5,w4],[w47,w0,w1,w2,w5,w14,w3,w4],[w47,w0,w1,w2,w5,w3,w13],[w47,w23,w0,w1,w2,w5,w3],[w0,w1,w428,w2,w5,w3,w4],[w429,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w430,w5,w3,w4],[w0,w1,w2,w5,w431,w3,w4],[w63,w80,w0,w1,w2,w5,w3,w4],[w80,w0,w1,w2,w5,w51,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_19 : LevelN true s19_T 8 s19_d_8_19 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 759 [828674942231462377,3096273073998600,11376261513653302283,12961393047404187833,13373756543294829024,9082359536241311968,711772808090951858,3310202067530026750,1979151349697240024,3869051307229780787,1154247948079567583,3459894811824239122,3644220837901369392,10030801358653462835,483266344100311876,13164497136626382400,13165345522832141126,16158987894599134018,289356552062501698,10583230701857932350,3473879891516502066,16445815100905112624,5062048059933082546,1946758678292350019,7727684671483428864,16160091957696005092,3676063487366283313,1739095515237195312,16798461932442097698,16734978091596775937,9261795262985701490,13270844454761523483,4468108621492329987,6294230270205841897,10499391586706085210,5959717320418825625,2314885530855286075,6456295247126790633,10030675881940111849,144653115710835092,155271003275666082,16864332102825316866,12690741193556527698,11811150849845578500,10923922600198019886,10644868647152757143,2314449093738993977,2427477591676952608,10232743510568737538,16155502710312208389,16797918539627405425,12725232534810082822,4268005256592535555,8102981641120084457,795893450047363472,16175425010284895817,4630509949660037186,17617682819549074912,1202656461455972397,16432240060140198624,810846248758151938]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_20 : List (List Nat) := [[w80,w0,w1,w2,w5,w26,w4],[w80,w0,w1,w2,w5,w3,w13],[w23,w80,w0,w1,w2,w5,w3],[w0,w1,w432,w2,w5,w3,w4],[w433,w0,w1,w2,w5,w3,w4],[w53,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w434,w3,w4],[w0,w1,w2,w5,w3,w435,w4],[w0,w64,w1,w58,w5,w3,w4],[w72,w0,w64,w1,w2,w5,w3,w4],[w0,w64,w1,w5,w14,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_20 : LevelN true s19_T 8 s19_d_8_20 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 688 [1954161573713480601,12803175090889013657,3882114976573296816,16184128239773102080,851700616465203,12817297323350563590,329571235969827506,16357077175175938302,626065227503066629,3782464792477143775,3488565901191065652,288260260562493440,4468101898729357566,2314330630679290450,8580169082956045102,8207252890046527344,1954599766402232910,7184281995175928466,16647401773843834411,1258599853578395144,1225290354510598433,7185089757902868913,1434206133658236459,5901754423310475521,2164515213579145296,8165679583595987686,10744275139479041310,3110692372985761973,11666326704572687030,16534813712786546183,3342199301030223461,94014735212944992,6133464975685058818,367893642969679184,8194149006724687365,648622112757186702,3126261457629523979,2162263626983826358,797332894638943755,5815642799720570466,2191295155820384437,13164831708348377975,3343554050592387504,3126261457183274843,16719646977620931510,3312528743387782657,9231959112581703529,9360172062905329198,8694014883147382912,9606183805137520648,10739836411148849632,16164973051954677061,7196939662805895025,17830234121926506270,759470085762676485,25614735892684296,103810335792736]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_21 : List (List Nat) := [[w36,w0,w64,w1,w2,w5,w3,w4],[w23,w0,w64,w1,w2,w5,w3],[w227,w0,w1,w2,w5,w3,w4],[w436,w0,w1,w2,w5,w3,w4],[w53,w0,w1,w58,w5,w3,w4],[w24,w0,w1,w2,w58,w5,w3,w4],[w41,w0,w1,w2,w58,w5,w3,w4],[w0,w1,w2,w5,w437,w3,w4],[w438,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w439,w4],[w440,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w58,w5,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_21 : LevelN true s19_T 8 s19_d_8_21 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 869 [8577397320528138720,5072179095268710533,7713268798372657376,4468420411575078923,4280027387114041395,7377820553809354854,6775104777283330144,7040927243851161702,6774229703875517286,1663866833835286630,1952062056473630482,799689861036060145,4256659396390654225,9270660786865182737,11790565113856032896,16086910854446228387,2388921275186940306,12835824203603257895,3108524508521900321,16330864246273024690,578721382704654346,9082153281210944008,16513361132342563300,7412958523969332582,9231962961140479750,7367895613990004286,430189810440753236,9223469096223716741,6162425697082343432,37300397300975643,10583324389708989701,1552949986742362,6365090784769736840,16178201518528792581,1740667841875156609,11547203073546126376,217026245243217950,13301394180489363508,2311160503041796995,12905917435738068000,808739765309778593,12982526096200773811,4612811961455904771,579416240636837952,12252051616848969864,217028452513626787,4749642310160171059,16440417000198376222,12820211597024820865,3765996342969336288,12950243530664281156,1203508020991503235,8680847371826934283,12733658955447843083,12734077596171186353,9818885894112981171,2164895184553486916,13294828651605930468,13447953246543431808,3689629935501724320,6946272468679265076,4890966372498928742,4630509856680206400,12696549065255945190,13126698115416671025,51008692749922]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_22 : List (List Nat) := [[w23,w0,w1,w2,w58,w5,w3],[w0,w441,w1,w2,w5,w3,w4],[w442,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w58,w5,w3,w4],[w0,w1,w2,w5,w168,w3,w4],[w443,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w444,w4],[w445,w0,w1,w2,w5,w3,w4],[w53,w0,w1,w2,w5,w3,w446],[w53,w0,w1,w2,w447,w5,w3],[w53,w63,w0,w1,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_22 : LevelN true s19_T 8 s19_d_8_22 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 823 [4878634548230897668,7052670304174488388,305686497703519232,4630509856674416132,4907519944304058368,217372642485841972,2461144811095531043,2820466823348234017,802248908322513435,11906148188507320978,361700864190382160,741867586364375200,1230071066181284990,1225290359506605847,1419074859985080753,1878373646902407467,361700864190424526,16187243983408242693,1763012432143654471,2188820070579836968,7518856714266300903,9477968045733672734,13131205140101503003,7218816117319805794,144500062784849182,382899451064091137,361700958718242933,1947984618976878597,3316150861941679018,4253932079127547395,3725514842357574400,6170746318431261982,10513012512129374544,13065704665970457433,12530595269288285107,766544344495153310,1203036216764533550,5788069248077443595,8471472456351135056,13417131506766928139,12036866645849848480,800283983580117562,6148310911943383822,804749237915692555,13088275346072343867,1953188246345155921,3121753983584373589,12817278220180863829,7971405072667902432,5788622921603755531,384219207536894037,2185290725583041877,6225756883282993638,208887456297379422,6153711860384616934,6126396349499532906,480372652586128693,11997121454896670366,4891092429910484646,6154500906120250179,16668638463720379728,16149443063083005698,3342198819648773733,7776]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_23 : List (List Nat) := [[w53,w0,w1,w2,w5,w3,w51,w4],[w53,w0,w1,w5,w14,w3,w4],[w46,w53,w0,w1,w5,w3,w4],[w53,w0,w1,w2,w5,w3,w13],[w23,w53,w0,w1,w2,w5,w3],[w0,w448,w1,w2,w5,w3,w4],[w228,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w449,w3,w4],[w0,w1,w2,w5,w3,w450,w4],[w24,w63,w0,w1,w2,w5,w3,w4],[w63,w0,w81,w1,w2,w5,w3,w4],[w36,w63,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_23 : LevelN true s19_T 8 s19_d_8_23 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 827 [5816685914995623173,5047959405294647385,9607594738267472981,612673747593561429,8622881090813842688,12288664914539191207,12279734992612995514,3316446890330990048,8576651257415633578,7895618701785837575,536885181595688966,747168928198230759,11650988276641628320,16149462824880441904,16149451066124017253,7650409160121957,3126257568489406512,6926080895555073542,5649168037913191904,16574968506460220912,4255781659442428674,3761665004520997808,12889331837534889440,2163449669232033793,458810834884648454,16318636982596403296,2455058169806615169,12826852188699959938,3126543304693524769,578721356384527030,16574062595366395496,1690856544164476785,12758990411752215783,3126543300497709329,1690838980166902454,9254930708791431655,410001778126389376,612522964946100959,2311476907875987575,8079020014273044500,9807441966634895488,13220065392340664448,17718908815496220273,13155871422139831045,9818381805377956707,3317816689218035316,2193787521589780657,10428226467098291075,12704627191624305544,12803980794392916704,4273466858749716144,361757277262930614,7373331253052155733,9347222904942657668,6364114418225657963,3311694390393067566,9908122624365779113,12057576598489027716,4924235760066168181,8615914220050470277,6052916460908885427,12999147757014513032,3682537339788062725,5447438785488206107,3674990291003870091,3354672]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_24 : List (List Nat) := [[w23,w63,w0,w1,w2,w5,w3],[w77,w0,w1,w2,w5,w3,w4],[w88,w0,w1,w2,w5,w3,w4],[w24,w0,w1,w2,w27,w3,w4],[w451,w0,w1,w2,w5,w3,w4],[w0,w1,w22,w2,w5,w27,w3,w4],[w0,w1,w2,w5,w27,w3,w6,w4],[w16,w0,w1,w2,w5,w27,w3,w4],[w12,w0,w1,w2,w5,w27,w3,w4],[w0,w1,w2,w5,w3,w452,w4],[w453,w0,w1,w2,w5,w3,w4],[w0,w120,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_24 : LevelN true s19_T 8 s19_d_8_24 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 880 [4629705254066480054,5072749065943705092,13143199117102441574,459895161218623073,433161419104323174,13033751780887102510,16114186308072182193,2234086344057819810,11736111324027624979,1347333936679296531,639934533071474987,578713102007667169,3311450705189406728,136368226557943642,2387385107559343230,12835824203603257895,3108524508521900321,16286954149906162354,578721382704613382,16112241162779041288,16464599369600858786,1954088218665485649,584910866515045134,6796179991875682792,3313983982867968488,2181404811413610474,1982068145584220698,11653725985234782330,12878786106273434537,722968732085398434,9259551091335234026,498212815467741312,302073165256012926,7490791159847116548,16083345502865586639,3509112470267378850,250082285241610675,4914436605125804848,13345232419526256551,17451975545969152176,17699954927110930733,289525798164094839,9619747298257067827,15721491132827775875,12889076850448603955,623751885765710641,3797436868781947050,19305285100450883,8102454230657632340,5094489476981880963,4274724536084279775,12262726257329218271,16404263984781516595,5445046258977353202,1960007592164215654,16195291837963059,1359879408419386419,17964711776386100726,3745356562812821420,2179639824107600499,9460738344948379833,9331509053463200798,3459888765538042242,16476551764261079811,4901803192695775409,13270845553778589880,1203036285498506114,13189795026657052939,12685262511368965024,12732714878110468944,13177682059116851378,9259542133467908864,12817385829023057931,13033467947559109088,1981056887128203744,2822105667965424162,2963846313820430770,2500125868313152290,5766020417942893234,12889071257651578112,6570176480489975282,5179226780249427444,5450548334815]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_25 : List (List Nat) := [[w89,w0,w1,w2,w5,w3,w4],[w24,w0,w1,w2,w234,w5,w3,w4],[w0,w1,w2,w234,w5,w3,w4],[w24,w0,w1,w454,w2,w5,w3,w4],[w24,w0,w1,w2,w5,w3,w74,w4],[w0,w1,w2,w5,w3,w74,w4],[w455,w0,w1,w2,w5,w3,w4],[w24,w0,w1,w2,w5,w456,w3,w4],[w24,w0,w1,w2,w5,w3,w51,w4],[w24,w72,w0,w1,w2,w5,w3,w4],[w24,w0,w1,w22,w2,w5,w3,w4],[w24,w0,w1,w2,w5,w3,w6,w4],[w16,w24,w0,w1,w2,w5,w3,w4],[w24,w12,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_25 : LevelN true s19_T 8 s19_d_8_25 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 916 [1274995750003126753,12758980435180067351,3104019804802717969,16214050838136165041,5787213827046133848,3312312723599913696,2181958965174394763,6003394189333955845,1969583787691297619,12718640359536480693,11889590995629907505,224619924656594990,13088967213219597059,3833976178857432993,9125170965432194229,840670792537246235,3475550457926236826,6147501812581871664,6004904697913636259,16508878700650974054,3942535454504211715,6147501803946096564,7735272331987475283,1969486276252206517,2670061435825902005,6124897383462483635,6579764856859421547,2355676187079139376,13057348949631873291,1968272395404857429,411335378970827019,13405935025244909619,12889499337859140464,7713288523019825334,16191941886138037680,12732433382339818929,2184617807756636338,13045614227037182551,6773947357495372627,16190969380834647563,810087047566669233,3820518362069665054,5803828966363600139,3843007894695269856,8882595864748497726,6580697283951819587,6360566157049641349,9621190210092565216,483902028402911,6126308827467121749,9535344514294953269,5888458383304261760,9607731744052905093,16080997420971873669,3312244914656247554,12067172231720858555,840816303922143098,2158550665143716699,8277387692758720339,1954065958552754264,4841846457792388915,17573931901689132979,12889021955431391057,834250246957200183,12889120003891353867,3167356981777456958,3476859670050116319,16084703184055804639,5417322047103447234,6287411331371234355,6052914123962266423,12917222801931449736,16073679074058300742,10658382009865550002,17633392139214654315,16085295322167959335,12906241182115184290,17704459315514135381,17846203165060309293,13142833069663975981,12912298649149767748,3312452360907473713,16427493115560850337,13495]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_26 : List (List Nat) := [[w0,w1,w457,w2,w5,w3,w4],[w458,w0,w1,w2,w5,w3,w4],[w41,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w459,w5,w3,w4],[w0,w1,w2,w5,w460,w3,w4],[w0,w81,w1,w2,w5,w51,w4],[w0,w81,w1,w2,w5,w26,w4],[w0,w81,w1,w2,w5,w3,w13],[w23,w0,w81,w1,w2,w5,w3],[w135,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_26 : LevelN true s19_T 8 s19_d_8_26 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 703 [207783382121308754,5849653846197022354,5789827062316421200,153715192308573984,3108524540470137266,10030675881942000306,1230865050837256596,1952047767242477842,3104019587917746433,3319171973035791025,361700971814392080,16437737182066764037,2676568774615768721,1970137208498788629,3122038620697220357,12819881176520676021,6456290056059609232,13372466249537282078,16884000631900117392,2202788164193098242,8815133653039624267,13063625205371730517,12892185715284810132,11059004058485631649,10635597565106299834,360378032214716569,5899749124286316942,6132501160176996432,2162572267628695984,7967398936367794695,4254091547246171104,10643043869998656256,16719716978852991038,3183473734180216321,9358513395849909225,11033402235492099102,11042264095425337744,10500592347947178251,576663111533324601,11037813272207164222,6994055084995984905,7650409160114224,17631595496817237507,3458825949970185261,266521748373364830,16157512143848992907,18303547255053042499,12889331846118311436,16149404550923567105,1232322814537186835,1274819257128000279,1419075753738285337,846140242276823339,828671162023675361,12707869718120267904,12731869790641107125,12973538195322827782,0]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_27 : List (List Nat) := [[w461,w0,w1,w2,w5,w3,w4],[w41,w0,w1,w2,w5,w51,w4],[w0,w1,w2,w5,w14,w3,w51,w4],[w462,w0,w1,w2,w5,w3,w4],[w463,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w51,w13],[w23,w0,w1,w2,w5,w3,w51],[w0,w179,w1,w2,w5,w3,w4],[w464,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w465,w5,w3,w4],[w0,w1,w2,w5,w139,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_27 : LevelN true s19_T 8 s19_d_8_27 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 955 [8224314480353514466,2356106200302494130,2572165765201078562,578715721998936094,12817385828900145160,49733239965790389,11048825587014612046,9646814111221767769,2186947724444704384,9574703943202537952,487196900869799966,135955748127506523,4195800648852373507,10101002987778546462,6573297273813963571,3793060594063098591,11718828808675001483,13441142250113835426,11934744046144758689,9818896309174287271,3508502246027338916,13274421717168071140,11579575092031816832,4842287739064937034,90637146904529731,11791397655418542107,12704901602638071643,266886017211644737,810718318854946952,9802093386142843056,3494934598276614272,793859714037363459,3509547934052713246,288303907069878283,288348298904002368,3761631811566845956,7711161115966964739,12923980061138596323,12803851670487314485,13092908803417196214,19338396990915766,4878775445606122500,4818922252966050628,288235049147433984,16357971246740356612,1946402776552851009,2674610414876209220,10525513297666179326,2315450208732979826,2966270213746139675,12838402588502373298,22530437709582419,12995993293109986565,812301645671056821,8183340833787939675,1950357781805601185,1346922742407016849,16216193512710058283,361707784645922900,136333991721250309,22715958630025995,2162468490959662757,6509113991653011635,13043837919800497573,13108383487722476368,12079140436709162656,11725732562020731816,3675834716653662267,2312845042941374643,361745925572403216,1948178132670697557,8072054583621341365,12923977091155783840,17776235623846597941,795871259859659821,3724524182381986224,45835]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_28 : List (List Nat) := [[w0,w1,w2,w5,w3,w51,w4],[w41,w72,w0,w1,w2,w5,w4],[w41,w0,w1,w2,w5,w14,w3,w4],[w41,w0,w1,w2,w5,w26,w4],[w41,w36,w0,w1,w2,w5,w4],[w41,w0,w1,w2,w5,w3,w13],[w41,w23,w0,w1,w2,w5,w3],[w0,w466,w1,w2,w5,w3,w4],[w229,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w467,w5,w3,w4],[w0,w1,w2,w5,w230,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_28 : LevelN true s19_T 8 s19_d_8_28 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 761 [11028076535461730437,6363656927859343753,9621147396945238104,5370411196244099888,7746675728770525470,4287964891182033728,14042106624847086264,3357967444979549522,16149438673566914960,12068204572051545689,12251203974855359136,13141557297449993637,216225560912035332,17919823308957692672,10030801358753418285,12734377706959974580,1953205488629713712,12804209694797929227,11385628379683095008,12961372374920859147,11039927265496072197,12682339999485214217,792645835398156288,16789612972581367835,18303166595919812866,3485803567283145486,775427276982476800,193655243540208414,16086298299120005163,241846043128368322,6558279388171033438,432348891183296512,4847527139445235739,1080304571408298123,2173436786781658627,2891910392779992616,153715192308573986,2500108175460438450,576998965401124923,4468108621492329992,1879991234077988073,12759221309194049297,12766319220960106897,16796625120823163666,137782553011559953,10512561034869868553,4749402112228540446,4801297490909635720,12144669574056284995,9520214029541812359,2207865129145047428,11065830520550828619,12262074402772457367,3761407419716610859,4612812194294792681,5303280558896447808,1947948160576389184,9259559294955794568,16835426977890448176,3312313071549297473,11032571938499473660,137706421271344052]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_29 : List (List Nat) := [[w72,w0,w1,w2,w5,w3,w13],[w23,w72,w0,w1,w2,w5,w3],[w164,w0,w1,w2,w5,w14,w3,w4],[w164,w0,w1,w2,w5,w3,w4],[w165,w0,w1,w2,w5,w14,w3,w4],[w165,w0,w1,w2,w5,w3,w4],[w0,w166,w1,w2,w5,w14,w3,w4],[w0,w166,w1,w2,w5,w3,w4],[w68,w0,w1,w2,w5,w14,w3,w4],[w68,w0,w1,w2,w5,w3,w4],[w0,w1,w5,w14,w3,w6,w4],[w16,w0,w1,w5,w14,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_29 : LevelN true s19_T 8 s19_d_8_29 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 893 [5094502202362421300,3311046342208602934,3692951810864067836,16158987894595433515,289356552010465346,230532421202752574,4269943804045493987,4630830716035511364,4847630501568987966,5620967616913540676,4629700691884901380,135955919250146272,8137143415227458307,11536945830284026298,3675476380470681138,11575563902177122986,3590177367042700078,1262100418210183731,8147487930866299217,1202902121022165425,1418962716881262865,12249947242982414926,11790494469156167744,5710617312984605603,13410443355056497677,216630296913342897,11718962173946062339,11543546123752874154,11791268443430629379,8237684618252565067,2821260741873181106,12842903988931301915,2318837441956555554,13419101857516265582,16162074031314062244,13410443202954657955,218600621750317489,6533034340992640515,5404383338186186842,5450686208101569247,11551766383105823066,8438428166550564362,5815718438480859573,6031774910160525653,4195677036167226789,5420279505460372666,1992748608594644687,16382408481912090638,12457483351151240369,12152967107373476416,16090010418771042334,1775748981057598930,1953304886201821224,1983703152095429048,9419344082532087960,16186117511748761643,3353561593085444163,11863505766590611551,17574172055005311140,4328768336934506282,7370988419674139166,2206941814255117131,15194896891344807499,7181582975467396662,16905003605354012515,7681482531854727825,12278688565364750246,1954124321003565175,16082387194150876023,3331840052305983409,3331153970744976298,12192192399333093862,6187427]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_30 : List (List Nat) := [[w0,w1,w2,w14,w3,w26,w4],[w0,w1,w2,w14,w3,w13],[w0,w1,w2,w5,w3,w97,w4],[w98,w0,w1,w2,w5,w3,w4],[w0,w468,w1,w2,w5,w3,w4],[w469,w0,w1,w2,w5,w3,w4],[w0,w1,w470,w2,w5,w3,w4],[w0,w471,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w99,w4],[w46,w0,w1,w5,w3,w6,w4],[w0,w1,w2,w472,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_30 : LevelN true s19_T 8 s19_d_8_30 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 744 [16225906378061708143,13021282403660182243,3329771885649246392,17429790493248293707,10800602996172614957,2177832589030822371,10320829104276049435,3759932220842704113,3662234857631512166,16095411146784801503,6714290023386017170,12819000197028523507,2177180895196635361,5748547945526354870,16365694167543651835,16479411706370580657,12152297155958349473,4187797685608429733,4299281829568593466,809419446562241083,9274331173973860529,12806578894644754443,1948775195235519344,12875987806650940074,3395146435481236400,806341024181986015,3331154419252939550,4194180256433909259,16193319433643139258,16318636984690757170,5917275683245145713,12833902629061034530,2355983565983851041,3110692304171807337,713572488862135222,9300346036570744350,1953205928169263377,1202902120921239985,1420370435446106385,7269145226513970974,2189879914541475614,16725916216493017575,16174520243800516626,16751004566721413185,8582483713309468721,1982578351694116743,7112937985795459224,4820593436521641515,16653838981289562598,12891302275945225729,817774646601784145,3126257587775247701,7270223031379376982,17430622595153782558,2512796515122143066,12829368719761415794,801132652435475216,8207388885999727918,3317814208618765230,7136827771253272755,7184280121593262894,8826619545938257451,17496439411812301134,4182276369874374429,3595614859320041056,8607274316035922766,2803244606851265766,3325101176414005534,2319326450796797448,7185034235365958171,10389349044741912107,30]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_31 : List (List Nat) := [[w473,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w474,w5,w3,w4],[w475,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w15,w3,w4],[w0,w1,w2,w15,w3,w4],[w23,w0,w1,w22,w2,w5,w3],[w110,w0,w1,w2,w5,w3,w6,w4],[w110,w0,w1,w2,w5,w3,w4],[w111,w0,w1,w2,w5,w3,w6,w4],[w111,w0,w1,w2,w5,w3,w4],[w0,w49,w1,w2,w5,w3,w6,w4],[w0,w49,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_31 : LevelN true s19_T 8 s19_d_8_31 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 812 [12780781508802713463,7343430427649171217,1243296645263832635,2193787649915960945,7055344503281848804,9331994177436554286,16653856125925622146,9236855478471433862,6814430696408909851,7055235586401723318,16651256038470620206,13141100970715192152,6147507204908264291,6045834430639899111,16581860095951104286,6853902280105781506,8515729871307285215,2527402381265022451,12889076947981591017,3834873576900714288,13220065529779592856,7164776110985148273,7607064773797794527,12948801888168142395,17428679997982187155,18145811254056463862,17518564833687227693,2189287349913902381,3310961695109125351,13022357027940329981,16347900304268244152,2157755759745973088,7359690478133088224,7234581878096027750,17538735616213335648,16588553693287591213,18375213876392355379,10893695095888879149,3043920947625190265,1921360335756551755,11865382127533219610,3691442274122206115,3311476840806267403,1807936938577893982,12759100362914993945,1346922742508099857,16216175942267285803,11758406804787472964,795793849905292195,810843527854289987,13970040897197498282,8615917673510743542,12271014082449911289,768473020038581003,12820072086838108074,13416427847203594288,12457765035340344820,8255822086625461218,8246814512903102898,16301661424820925074,4470561700096434853,838689880230857483,6773607401029084346,16009732633874084019,17515026107311514335,10928559149065154333,10015493170794718073,12252899527719872075,16864753205439847002,3511131174143537329,17500789870756230330,360821392597652897,8207016476452053162,1969568723911415189,13054619984225203605,805669543360150354,5449560307389826277,807798046043710650,179]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_32 : List (List Nat) := [[w55,w0,w1,w2,w5,w3,w6,w4],[w55,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w6,w26,w4],[w36,w0,w1,w2,w5,w6,w4],[w57,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w6,w13],[w23,w0,w1,w2,w5,w3,w6],[w0,w1,w2,w5,w3,w43,w6],[w25,w0,w1,w2,w5,w3,w6],[w0,w476,w1,w2,w5,w3,w4],[w477,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_32 : LevelN true s19_T 8 s19_d_8_32 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 777 [17780738197563175391,8615917673511534381,16090066567546416633,12550963322039432209,9984448346494546858,12264158436433474026,5452245765950845747,16724161368917603039,17500849306282268785,13301513958782109829,4749125227495566211,11666625690080634026,3350874832470143720,809040764949734307,4661758255468659467,18226594891116883723,2164827210029175341,5430790298334862923,11065875817487786782,12818101108192884491,11065538561672524208,13189648144737022947,9119989405495374256,10851768070877683351,18298652553874354073,5405176075471004205,2182891268378911518,12731871528457180131,2531888354334305841,12223248034930316051,8121972664562228025,3112879268501336499,17996911262876021547,17502019747856772893,3595195262562457389,12732207327427638186,838701124442540848,3509961202782059066,3314633791803379467,3474495086793975490,17510895880824053811,9108480627487174445,12912694579259913827,7490294748954190641,3917651628041922091,4265948861827325539,8038694382841606963,3950270332020935934,7148905044849910627,3702862980074112739,3581262322401174374,207108537014249059,16190972182579523057,7774021298218460337,18022925351190935210,7395872275392237357,3317779251598091787,7953604002122540259,18135779821047506475,16641414090540964893,16887986204955057713,2164857245556157938,7372161636362038778,11791318876957601386,2587069665803395886,2486587680354339678,2963845752018380263,7112937786714491682,805583475991294646,12731832760262352907,9300346036570744320,12759033211718684945,3126543300497709329,12961709861379990198,12732489915940868368,16586951713109435968,124482]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_33 : List (List Nat) := [[w0,w1,w478,w2,w5,w3,w4],[w0,w479,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w100,w3,w4],[w0,w1,w2,w5,w3,w6,w4],[w16,w23,w0,w1,w2,w5,w3],[w0,w480,w1,w2,w5,w3,w4],[w231,w0,w1,w2,w5,w3,w4],[w0,w1,w232,w2,w5,w3,w4],[w0,w481,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w101,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_33 : LevelN true s19_T 8 s19_d_8_33 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 747 [3333199358620865256,819240509433449227,13274509553466547816,3126543330470037889,7136810377819153078,16511626857836078126,8207248129844584049,13084394345628546446,13126633256984859984,5815243600257332578,795739547516397141,2160903046192705120,3595846323364093948,7136810344700326190,4050205240949073694,8606861466645236491,3701504924433704731,7184960151453567771,5706889648972936747,11666889509365153756,2175774212686455457,8583413000523063785,10428526836017884794,3667682837041101465,7184290793294239607,3907826735733499435,7378134653760419430,13143252052629022308,10037269351101052513,18379716875105241931,16578645179324374301,7954313921616567857,4508915379050484451,11683025875890229986,16823507707844735602,11545860218317681266,2205086160268111370,10655685564690643531,1270421162895151438,1950368644543394161,1346905127141960057,4747144291386908987,11113249886325367978,12623013894519301150,2889103222627013700,9914989323066690212,9837883055101872670,13312409568989120394,3135270856413845393,16835761758361236408,1521816747352388673,10583646049436767525,8454845799964205086,8280282548199772597,6509174062846792629,12819954423850854734,16806881412289022884,16091411993816189681,2527402384215913010,9463157562156560873,11793293432530240339,11763009296032996154,1986572841033066915,16806082179568481145,1]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_34 : List (List Nat) := [[w12,w0,w1,w2,w5,w26,w4],[w12,w0,w1,w2,w5,w3,w13],[w23,w12,w0,w1,w2,w5,w3],[w482,w0,w1,w2,w5,w3,w4],[w483,w0,w1,w2,w5,w3,w4],[w0,w484,w1,w2,w5,w3,w4],[w485,w0,w1,w2,w5,w3,w4],[w102,w0,w1,w2,w5,w3,w4],[w0,w486,w1,w2,w5,w3,w4],[w487,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_34 : LevelN true s19_T 8 s19_d_8_34 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 744 [10500583132856488089,6700704366457330462,12733614805390590687,5418024651267656496,11037820257308042014,3473173296781676089,4391817984880074544,16580897244092522547,16099522797229531827,16599760141573551874,3908621889062723125,5418739874188178662,4747721115103868510,16357992226636366595,4764234899230962097,3703422204091693007,7161679859745709622,5841595195379311414,1808496179169829233,10453330940080001307,4026564493313774513,12961430372772525025,806200425639575728,234240716050416395,5918437867192890436,2965938879902950002,2572278982409097755,16301688294136263346,12733611485158367753,12731726933234249216,1523647186740661760,5971785249611441445,10778551345089238814,4276539159454765493,6031363692810677077,12906758963872026686,12920265139842592944,8207836881633151792,1984268301072107688,13301524127167514776,4630237234207402883,9241456807061963488,3473122933278147422,4625391087777942283,3038269534247339011,11651351385576462874,8798804119283018153,18424010170690151354,16889393575087799581,2207296750023814705,3596720560697029347,12732554264361087722,712300537836166704,8224278953463004818,1954599766401917474,12838394410616918457,2203914014635866914,1506803728260838283,1662138423916435473,10489368533024551195,1346905127136205614,16796624583929618747,10384898183099588113,16797936129175208000,2101380297729]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_35 : List (List Nat) := [[w0,w1,w488,w2,w5,w3,w4],[w0,w489,w1,w2,w5,w3,w4],[w0,w1,w2,w103,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_35 : LevelN true s19_T 8 s19_d_8_35 := levelStep_fast (nl := 655) (nx := s19_x_7) (decHints s19_P 240 [3315779795902010088,6812144153910677657,9837883079512725611,11032559839289771914,9491366560935779099,4749330787730634795,5902323582226262302,2203914013502427729,13075451262271066592,1958663112166297681,280695778193396661,12819810807776712021,16077450310554192696,8299564578561127969,2202791462727979754,16396016943538773579,11754018552586903185,10500769983442625513,11795977052777707803,16374687722963184171,7827]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8 : List (List Nat) := (((((s19_d_8_0 ++ s19_d_8_1) ++ (s19_d_8_2 ++ s19_d_8_3)) ++ ((s19_d_8_4 ++ s19_d_8_5) ++ (s19_d_8_6 ++ (s19_d_8_7 ++ s19_d_8_8)))) ++ (((s19_d_8_9 ++ s19_d_8_10) ++ (s19_d_8_11 ++ s19_d_8_12)) ++ ((s19_d_8_13 ++ s19_d_8_14) ++ (s19_d_8_15 ++ (s19_d_8_16 ++ s19_d_8_17))))) ++ ((((s19_d_8_18 ++ s19_d_8_19) ++ (s19_d_8_20 ++ s19_d_8_21)) ++ ((s19_d_8_22 ++ s19_d_8_23) ++ (s19_d_8_24 ++ (s19_d_8_25 ++ s19_d_8_26)))) ++ (((s19_d_8_27 ++ s19_d_8_28) ++ (s19_d_8_29 ++ s19_d_8_30)) ++ ((s19_d_8_31 ++ s19_d_8_32) ++ (s19_d_8_33 ++ (s19_d_8_34 ++ s19_d_8_35))))))
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_8_0 s19_l_8_1) (LevelN_append s19_l_8_2 s19_l_8_3)) (LevelN_append (LevelN_append s19_l_8_4 s19_l_8_5) (LevelN_append s19_l_8_6 (LevelN_append s19_l_8_7 s19_l_8_8)))) (LevelN_append (LevelN_append (LevelN_append s19_l_8_9 s19_l_8_10) (LevelN_append s19_l_8_11 s19_l_8_12)) (LevelN_append (LevelN_append s19_l_8_13 s19_l_8_14) (LevelN_append s19_l_8_15 (LevelN_append s19_l_8_16 s19_l_8_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_8_18 s19_l_8_19) (LevelN_append s19_l_8_20 s19_l_8_21)) (LevelN_append (LevelN_append s19_l_8_22 s19_l_8_23) (LevelN_append s19_l_8_24 (LevelN_append s19_l_8_25 s19_l_8_26)))) (LevelN_append (LevelN_append (LevelN_append s19_l_8_27 s19_l_8_28) (LevelN_append s19_l_8_29 s19_l_8_30)) (LevelN_append (LevelN_append s19_l_8_31 s19_l_8_32) (LevelN_append s19_l_8_33 (LevelN_append s19_l_8_34 s19_l_8_35))))))
def s19_x_8 := toC16 s19_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_8 : 417 = s19_d_8.length := by decide +kernel
def s19_d_9_0 : List (List Nat) := [[w9,w0,w1,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w3,w4],[w17,w0,w1,w2,w5,w3,w4],[w11,w0,w1,w2,w5,w3,w4],[w66,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w52,w5,w3,w4],[w62,w0,w1,w2,w5,w3,w4],[w82,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w28,w3,w4],[w38,w0,w1,w2,w5,w3,w4],[w71,w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_0 : LevelN true s19_T 9 s19_d_9_0 := levelStep_fast (nl := 417) (nx := s19_x_8) (decHints s19_P 1083 [2305122955217917137,1108151654857769208,10345610364273106807,17947321374000025366,18027659785359679301,9652404872936038280,266762545882278699,72441687888166415,4991396865833500929,13974745807547860229,5300720233780022063,184892814721834076,5027640707352530780,3255867301807775984,4774380763691691805,578723615105761858,578721385941088504,10316498660944225784,3400153939203132925,4543392197407313671,17374635735845377008,720452597289712101,4258703830675136735,4261164679570829883,11477971477788038896,17323641628430450933,7802379977323102259,18018773126397891692,12785967769622442294,17334666145778212609,3099516203445586957,11459989264918053553,72340172841946619,9259542123265458433,224982129145053312,8970131235074602303,450214846245314308,8057769073427379188,2900114933731515731,11813600361793931583,5052795587427639728,6724916765953112873,4774872097072665330,6075991699623117314,6076570531069620308,4599283608807474260,11458437885939676158,17583864442432577292,8606747736622548086,1954125598472763503,16102464025480007159,3130766157044741344,17378953560205824951,7899056124957126157,17641997829808449310,16592867061767904781,13694872202817543793,3418797274319942374,17452013717512714866,16203853767642377741,17446678806152476591,17501039888879055576,17388297789505552141,11957302704019056534,751856704326969255,16085119073388064991,4268197546338888176,4261164717715710646,3508105577532239920,17356664121494817638,17973778086932389662,3652157266971394077,10643959958299971867,4702104643661685681,2048881897506273911,11938889118938083091,17596865694555166458,8825501060136480797,17610956237417379450,8606380947195454586,2197477202474172895,8606862084629460763,8266141033942815199,8335932502481024811,2189412570742333472,410637319680417655,10266148276736889311,7426962650945226160,3201820607341666334,17502944052995104283,841894837693510314,2004416233062797791,17339969991011921934,17350944406281187613,17473314673120309476,18424017297190384294,5729174623231107613,5700180492420113663,3815726641573257650,16497444355594330239,5757005843051819563,4545591127739261375,193391721643912964,17373744493528150455,4252155796494848023,12848503771055063297,12971492895722836193,4629770902234329569,4836288970388020032,16102072860070457823,16102072861448685408,3593759882149971808,3593757711887473048,11075228864381163930,13342919645273690553,8003479137586254867,4702090734338020126,16808418161145491935,2202791411990076913,296665503455546164,513036099]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_1 : List (List Nat) := [[w0,w1,w2,w5,w3,w50,w4],[w47,w0,w1,w2,w5,w3,w4],[w80,w0,w1,w2,w5,w3,w4],[w0,w64,w1,w2,w5,w3,w4],[w0,w1,w2,w58,w5,w3,w4],[w53,w0,w1,w2,w5,w3,w4],[w63,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w27,w3,w4],[w24,w0,w1,w2,w5,w3,w4],[w0,w81,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w51,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_1 : LevelN true s19_T 9 s19_d_9_1 := levelStep_fast (nl := 417) (nx := s19_x_8) (decHints s19_P 1053 [10520974200407793696,3355817098572739039,234713858605707867,10427031463497162843,3251359520341180895,891957948482258463,13333763836394336347,6598932295181783669,12978803528065661214,14131715205120336304,16437564354793961136,833369495835934475,11041457075211352923,16089847532607909657,6608734794580168785,12789961609605487383,1392139106048324022,1446803044830458939,10858648130159567071,1448289880787251385,7778960401846191540,9592087423149531028,10859789837764599369,795892879255472907,11173226966580947785,17985464989738121483,17976633712344417565,5899594262673745181,12878487001772038559,11466200090060336018,13356536202977616685,2161835431593933608,3497897990655819673,7276008899154667779,5731678669655181721,7358309516652781207,2163798140989212023,16102372391879782879,8612604284541761377,8752597862085783991,7052482772030633787,7052449777447153274,12722242757171027563,9520161832634253061,3539257216947169096,8643782043739121652,7220453405837540084,3348179652880234310,7242757830540349315,8825497396795275910,17548267268833966714,9167498743710766877,3726776394613213578,7248295060859479070,17335469561035683142,13090828457208166173,10744189236035051265,7184811267573882355,16090001796615995871,16203798628567069313,5899437464394070696,13796530787478555397,7292814465098384763,7502424512101250230,17727015884552829562,13142497799838267421,9358329914452834164,9358323559609137018,8631181634547971963,9528335567666001815,2158481448378529608,6945077590848042177,2159482582892472094,8207394400144062680,17502766018067455902,3389162094919551261,2004416233062023232,4897899856315412494,9224502352057802224,577271883437579136,9835728553352103944,2160126215451361031,1006942503805509497,10411789637741819030,9489252266988853240,16111080059586129963,17706216329850472800,16101791555234164899,10511246455809637777,729012844081650559,6429484393698533855,6030987490678103867,17338310988173199600,1955439587919699997,98800323983770495,3390678184486081781,11664134614125961656,2157753852706774869,18356542467498696554,17861753718587875109,16112070078982348581,17654209064262933153,5899467653053984269,11286547989519174551,17950107425845665687,11041452522661866013,6004340337826933547,11502720734197613023,12819781321317922094,8865786648958569272,5225335133750100175,4621220183128608244,8933183723054086507,17629895797014994420,9548158450310335261,11502720768452458603,10329995873557118731,17903419350771479984,6582934109614209175,10196010703178632084,5094010344361126683,837528561776638799,268011743387271353]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_2 : List (List Nat) := [[w41,w0,w1,w2,w5,w3,w4],[w72,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w14,w3,w4],[w46,w0,w1,w2,w5,w3,w4],[w0,w1,w22,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w6,w4],[w16,w0,w1,w2,w5,w3,w4],[w12,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w26,w4],[w36,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_2 : LevelN true s19_T 9 s19_d_9_2 := levelStep_fast (nl := 417) (nx := s19_x_8) (decHints s19_P 970 [17321395825853637365,17666765606098684701,17720290075907414983,6895538760469033179,23562202215308091,2159808121111774645,17319604269385190387,385993941613336077,17695715644807026949,410322204685096461,2950061295964041401,5484811157990406411,11028067238335608240,11059747742773157369,11067809250328687071,10500592901987834775,9818895209394158366,10614051128697897796,7052388842939358713,17503668357038310283,12916861522277845308,5545113732541180232,4561035853232730601,16264942994095733372,12281225757057621489,13780946552260260527,16101695111382244851,17429413621988502625,17811640317402800068,2157381674237635869,1977609877662774044,7451107518472759086,4475308032233249563,10158593667007061494,7112937857380851187,2159325712068360747,2159326200482723757,13195014594746611661,4285587906990405489,17554946632333357751,13220139744759983921,17430934294844092897,7159416302433953821,11310633103905397534,2592999293096932583,17802199325746656575,10606854531380930376,8921484418325014046,16804797040224498494,16126536433394982497,4285587478722541025,8337209038520134519,10776883431382874430,12285326386022808862,834084151956201271,18058775768902465803,7371176658891562934,4008731042888984395,18072415334925643961,17158149301915351703,12236128247314343499,17346009132655147383,14961437336192941597,17428758068244716456,10838325318106696546,13131154349519843510,8591639602579758946,8610633961253576183,16690091692758343159,8582584884812280241,13198769264241930719,2197544764425892083,12734267909685255667,16102934872664958608,17830285908851112097,7569156320009840492,16112074715517017902,16112083903570353649,2159915838316584945,1988780151987616191,17562116131080869751,17544518938272206744,13142825227710857757,10658886248501324404,11058491746997914398,11033869637052168567,4624621455708911161,18383528722379151001,17345928542637218761,815202055948405579,6584313177317618735,2169427921643207547,3311151294110759929,3311231978065300336,14923551869949926272,10430303610101359031,3966418862323401439,10655995397660017375,3510850127172016923,11066382990936050491,11068443668571095775,10924891430448792287,2169487863251337951,10439127962626003897,16203913036307575794,4746680886863000379,3854953168522418587,4331884400135065843,17983402970539604153,10439822821755034108,7201941525522640411,17429412603571955311,16115319815184253981,8655348659252278113,5484805517906928054,9015627774561530767,3471701569999080987,3326782621745880619]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_3 : List (List Nat) := [[w23,w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_3 : LevelN true s19_T 9 s19_d_9_3 := levelStep_fast (nl := 417) (nx := s19_x_8) (decHints s19_P 38 [17969114277221211707,12613173667253665657,2158437112145321463,10889132975236780004,9159788418089648607,2169412263912387838,3313789366976771471,1973056]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9 : List (List Nat) := ((s19_d_9_0 ++ s19_d_9_1) ++ (s19_d_9_2 ++ s19_d_9_3))
theorem s19_l_9 : LevelN true s19_T 9 s19_d_9 := (LevelN_append (LevelN_append s19_l_9_0 s19_l_9_1) (LevelN_append s19_l_9_2 s19_l_9_3))
def s19_x_9 := toC16 s19_d_9
theorem s19_n_9 : 34 = s19_d_9.length := rfl
def s19_d_10 : List (List Nat) := [[w0,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_10 : LevelN true s19_T 10 s19_d_10 := levelStep_fast (nl := 34) (nx := s19_x_9) (decHints s19_P 62 [69840966204116301,8138486177728672015,4263549007105480991,6853148169560192655,17910713450839631349,17824995791096986529,13976938902504545157,17418567777788832571,13767287643864505282,62042803]) s19_cfg s19_l_9 s19_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 11 := lowSearch s19_B s19_l_10 (by decide +kernel)

def T_raw : Nat := 17215830811738696328
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 15]⟩], 16⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 11 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 11 ≤ t := by
  by_contra! hlt; exact tooSmall_direct (T := T_raw) (Tp := s19_T) (V := 11) (by decide +kernel) s19_B (by change LowN true s19_R s19_T 11; exact s19_L) h hlt

end PEqualNP.Outside.L_meta_133308

theorem PEqualNP.Outside.L_meta_133308 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811738696328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811738696328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.L_meta_133308.upper, PEqualNP.Outside.L_meta_133308.lower⟩

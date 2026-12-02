import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130945__k13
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
def w0 : Nat := 14757395258967641292
def w1 : Nat := 18374966859414961920
def w2 : Nat := 18446462603027742720
def w3 : Nat := 12297829382473034410
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18446744072277895850
def w6 : Nat := 6148914692668172970
def w7 : Nat := 18446744069414584320
def w8 : Nat := 12297829379609722880
def w9 : Nat := 18442521884633399280
def w10 : Nat := 2863311530
def w11 : Nat := 18446687779573189836
def w12 : Nat := 281470681787050
def w13 : Nat := 18446744073703980970
def w14 : Nat := 18446742978492890880
def w15 : Nat := 4293984240
def w16 : Nat := 18398892597518729130
def w17 : Nat := 4289396650
def w18 : Nat := 12249977904850556160
def w19 : Nat := 18422818335611355050
def w20 : Nat := 18446687779286863052
def w21 : Nat := 3689292520605548544
def w22 : Nat := 12295014589755599520
def w23 : Nat := 12295014591186927600
def w24 : Nat := 18432388630850633676
def w25 : Nat := 18374966859426103210
def w26 : Nat := 18446744073692839680
def w27 : Nat := 18446687778141538440
def w28 : Nat := 18446462601596108800
def w29 : Nat := 67555025218437360
def w30 : Nat := 11574427652744826960
def w31 : Nat := 280375465148160
def w32 : Nat := 18398892597507587840
def w33 : Nat := 18374686483949813760
def w34 : Nat := 6148914694094258090
def w35 : Nat := 6148914689804861440
def w36 : Nat := 18229723555195321596
def w37 : Nat := 17723342345412999930
def w38 : Nat := 12295014588324271440
def w39 : Nat := 6147507297740455920
def w40 : Nat := 1431328080
def w41 : Nat := 71777214289019050
def w42 : Nat := 72056494543077120
def w43 : Nat := 18422818335600213760
def w44 : Nat := 187647121205930
def w45 : Nat := 723401728380766730
def w46 : Nat := 6148914691230946560
def w47 : Nat := 4291624908
def w48 : Nat := 6147507294877799760
def w49 : Nat := 12297829379610378250
def w50 : Nat := 17361641481306831610
def w51 : Nat := 18442521883202071200
def w52 : Nat := 18442521884634054650
def w53 : Nat := 17216961135462248174
def w54 : Nat := 71776119077928960
def w55 : Nat := 12297829383904362490
def w56 : Nat := 18446744073423220462
def w57 : Nat := 14757451334060670924
def w58 : Nat := 17723342345244569840
def w59 : Nat := 18442521881770743120
def w60 : Nat := 18446744072850558156
def w61 : Nat := 47851476196393130
def w62 : Nat := 17207390839937752524
def w63 : Nat := 12297829382461893120
def w64 : Nat := 12249977907702726400
def w65 : Nat := 57421771435671756
def w66 : Nat := 6148914693813497582
def w67 : Nat := 4008636142
def w68 : Nat := 18442521880339415040
def w69 : Nat := 13889313184910721216
def w70 : Nat := 48038393173158570
def w71 : Nat := 17361657973812822000
def w72 : Nat := 14757395259252858316
def w73 : Nat := 1426085120
def w74 : Nat := 1430541636
def w75 : Nat := 12297829383903576046
def w76 : Nat := 3674993371882992384
def w77 : Nat := 12295014586892943360
def w78 : Nat := 281470681808810
def w79 : Nat := 6148914694015613690
def w80 : Nat := 18374967589559402410
def w81 : Nat := 18446687779572075724
def w82 : Nat := 4278255360
def w83 : Nat := 45036683473715280
def w84 : Nat := 15987178197501275886
def w85 : Nat := 18446462603022172160
def w86 : Nat := 6148914690950186052
def w87 : Nat := 11574427655439708400
def w88 : Nat := 18446744072277240480
def w89 : Nat := 17294086455919964160
def w90 : Nat := 12297828652328593920
def w91 : Nat := 12249977906276641280
def w92 : Nat := 6193951376141888250
def w93 : Nat := 12295014589760842480
def w94 : Nat := 18082228416717846000
def w95 : Nat := 18443929280992444410
def w96 : Nat := 14757451551958674090
def w97 : Nat := 1012762419733073422
def w98 : Nat := 18442521880344658000
def w99 : Nat := 67555025219092730
def w100 : Nat := 71777214277877760
def w101 : Nat := 18446744073625336570
def w102 : Nat := 1085102592486935050
def w103 : Nat := 17365863605790044400
def w104 : Nat := 3472328296227680304
def w105 : Nat := 14757451553103998702
def w106 : Nat := 18446649520004486400
def w107 : Nat := 6144129546477961164
def w108 : Nat := 2814795580091050
def w109 : Nat := 18446744070845912400
def w110 : Nat := 3689348814455579170
def w111 : Nat := 45036683484201200
def w112 : Nat := 15987178196928613580
def w113 : Nat := 14757395259540303598
def w114 : Nat := 67555028071262970
def w115 : Nat := 18374966856562791680
def w116 : Nat := 18085043209519168250
def w117 : Nat := 17361376567555522560
def w118 : Nat := 18432332555757604044
def w119 : Nat := 730144440490
def w120 : Nat := 18442521884632350688
def w121 : Nat := 16131837570835270860
def w122 : Nat := 6151729482521640960
def w123 : Nat := 17361641480868913376
def w124 : Nat := 18429010879589711808
def w125 : Nat := 18446639212082974800
def w126 : Nat := 6872211559338147840
def w127 : Nat := 4957412935087196364
def w128 : Nat := 6196671615153930240
def w129 : Nat := 1085099281151364108
def w130 : Nat := 18443929280991789040
def w131 : Nat := 17216961134889585868
def w132 : Nat := 1145324612
def w133 : Nat := 1085102592554307086
def w134 : Nat := 3689348814725067314
def w135 : Nat := 18420003542893920160
def w136 : Nat := 18446744073456906480
def w137 : Nat := 4210752250
def w138 : Nat := 2862656160
def w139 : Nat := 18158791861047721212
def w140 : Nat := 18158790778715962368
def w141 : Nat := 278159262022908
def w142 : Nat := 14771750482783227084
def w143 : Nat := 18374779942438196480
def w144 : Nat := 12249978636421081770
def w145 : Nat := 12295014591185879008
def w146 : Nat := 6124988955990490880
def w147 : Nat := 18442521884628156320
def w148 : Nat := 2814797006176170
def w149 : Nat := 18442521884622913360
def w150 : Nat := 225177690754252
def w151 : Nat := 9838263504833102916
def w152 : Nat := 5832250511867289840
def w153 : Nat := 17361588498421825728
def w154 : Nat := 1080880403494997760
def w155 : Nat := 18446727516610621680
def w156 : Nat := 14699750063333179596
def w157 : Nat := 17365880098464464880
def w158 : Nat := 12297641735351828480
def w159 : Nat := 281251638476748
def w160 : Nat := 14771806557876256716
def w161 : Nat := 12295014586898186320
def w162 : Nat := 18420003542888677200
def w163 : Nat := 6148895927956048008
def w164 : Nat := 23925738103767210
def w165 : Nat := 3435973836
def w166 : Nat := 1229782938533634594
def w167 : Nat := 17361641479790960800
def w168 : Nat := 4288741280
def w169 : Nat := 70369817935872250
def w170 : Nat := 6148914691152302160
def w171 : Nat := 17361641478443520080
def w172 : Nat := 9838263505978427528
def w173 : Nat := 11574427654092267680
def w174 : Nat := 2459565876494606882
def w175 : Nat := 18226345803934399728
def w176 : Nat := 1085086035472220160
def w177 : Nat := 18442505391958978800
def w178 : Nat := 18446743854666219468
def w179 : Nat := 14699974363705298124
def w180 : Nat := 18442521678473920448
def w181 : Nat := 6872295448639409292
def w182 : Nat := 12297829381040264516
def w183 : Nat := 6151729483947726080
def w184 : Nat := 17361588498152341696
def w185 : Nat := 18446462603027764480
def w186 : Nat := 56294136357410
def w187 : Nat := 281470681804526
def w188 : Nat := 18442521884549511920
def w189 : Nat := 18446744070845125956
def w190 : Nat := 68962421577482490
def w191 : Nat := 18446744073709529770
def w192 : Nat := 18446556426588367530
def w193 : Nat := 93823560624810
def w194 : Nat := 5787213828393574560
def w195 : Nat := 6124988954564405760
def w196 : Nat := 14757395257822316680
def w197 : Nat := 18374966857988876800
def w198 : Nat := 18432388630852861934
def w199 : Nat := 18432388627989550404
def w200 : Nat := 6144129543616877892
def w201 : Nat := 18445336675919506090
def w202 : Nat := 71777217141189290
def w203 : Nat := 18085043209350738160
def w204 : Nat := 3689348813882916864
def w205 : Nat := 1085102592318504960
def w206 : Nat := 12249977906287782570
def w207 : Nat := 12321755120565660330
def w208 : Nat := 13892690936171643084
def w209 : Nat := 48131851661541290
def w210 : Nat := 186916976765440
def w211 : Nat := 18229726853730205692
def w212 : Nat := 18438018216285503456
def w213 : Nat := 18438018216283406272
def w214 : Nat := 16204198715729174752
def w215 : Nat := 16204198715190198464
def w216 : Nat := 18446687779303705804
def w217 : Nat := 1085099281134521356
def w218 : Nat := 18446650248717271040
def w219 : Nat := 18420003542899163120
def w220 : Nat := 1012762419699387404
def w221 : Nat := 3689292520319221760
def w222 : Nat := 18446687779573172360
def w223 : Nat := 3689292521750855680
def w224 : Nat := 18446462602741415936
def w225 : Nat := 18446462603027760196
def w226 : Nat := 18446462601882435584
def w227 : Nat := 1080880404837195520
def w228 : Nat := 14757395258900269256
def w229 : Nat := 18446462602943528960
def w230 : Nat := 281470681807610
def w231 : Nat := 18446462603027763280
def w232 : Nat := 18446462601680322560
def w233 : Nat := 67555026560635120
def w234 : Nat := 14757395257826773196
def w235 : Nat := 17361641481222288880
def w236 : Nat := 17361641479796203760
def w237 : Nat := 18446462601601679360
def w238 : Nat := 17651002172558080248
def w239 : Nat := 12731870418423541872
def w240 : Nat := 18394107449897975688
def w241 : Nat := 13474975695763437312
def w242 : Nat := 18446537661876242568
def w243 : Nat := 13527405907741704192
def w244 : Nat := 17433981653993321202
def w245 : Nat := 16204198715459686608
def w246 : Nat := 18379752007035715362
def w247 : Nat := 17149969068502080768
def w248 : Nat := 18446612720724689988
def w249 : Nat := 8608349215891587072
def w250 : Nat := 18397485201159684000
def w251 : Nat := 12610271372766109440
def w252 : Nat := 18376374255774007050
def w253 : Nat := 18014673391499408640
def w254 : Nat := 17721934949053954800
def w255 : Nat := 11596945994489549040
def w256 : Nat := 17363048877497446650
def w257 : Nat := 17339123139393679440
def w258 : Nat := 15987159432789150924
def w259 : Nat := 9838338563681602764
def w260 : Nat := 17723336826380022000
def w261 : Nat := 11574515957272473840
def w262 : Nat := 18398892232446508800
def w263 : Nat := 12250071363338960640
def w264 : Nat := 17361647000171379450
def w265 : Nat := 17361553176610754640
def w266 : Nat := 18374967224487182250
def w267 : Nat := 18374873400926557440
def w268 : Nat := 4539697694678990592
def w269 : Nat := 18446674533894045888
def w270 : Nat := 4557361348983324672
def w271 : Nat := 18446475848706886668
def w272 : Nat := 17578393774649966592
def w273 : Nat := 3526372316402430192
def w274 : Nat := 18446686903399861248
def w275 : Nat := 3746713415867891712
def w276 : Nat := 18446463479201071308
def w277 : Nat := 18389041707765399552
def w278 : Nat := 17577817561837401072
def w279 : Nat := 13902824189954408688
def w280 : Nat := 14974412466062085324
def w281 : Nat := 13889326430589865164
def w282 : Nat := 57646071807790284
def w283 : Nat := 67818908009165040
def w284 : Nat := 17361377598347673840
def w285 : Nat := 4919131755279862988
def w286 : Nat := 12295014591187582970
def w287 : Nat := 6147507297741111290
def w288 : Nat := 47851476201636090
def w289 : Nat := 1085102592520621068
def w290 : Nat := 13527612320434006698
def w291 : Nat := 12297829382304604320
def w292 : Nat := 1085102595181816490
def w293 : Nat := 17361641481390718970
def w294 : Nat := 1347440720
def w295 : Nat := 1431633920
def w296 : Nat := 4919131754134538376
def w297 : Nat := 361700864274598410
def w298 : Nat := 6148820869107548160
def w299 : Nat := 12297641733920194560
def w300 : Nat := 868082074056920076
def w301 : Nat := 14699973487531969536
def w302 : Nat := 14757170082422194176
def w303 : Nat := 225176545447116
def w304 : Nat := 264913582878960
def w305 : Nat := 17506321826814554866
def w306 : Nat := 922126094231669964
def w307 : Nat := 1148435428713435120
def w308 : Nat := 1152640029898506240
def w309 : Nat := 17365598692207165440
def w310 : Nat := 192153581282568874
def w311 : Nat := 72057370716405708
def w312 : Nat := 17072280789786094828
def w313 : Nat := 17293823603921387760
def w314 : Nat := 11574438649208548000
def w315 : Nat := 14757432642362994380
def w316 : Nat := 17361652476254681840
def w317 : Nat := 71776995251257548
def w318 : Nat := 18158513701785698304
def w319 : Nat := 18374967941746720764
def w320 : Nat := 18374689782484697856
def w321 : Nat := 71209853409623292
def w322 : Nat := 18229446478265057532
def w323 : Nat := 12249790989299875840
def w324 : Nat := 12297642465496268970
def w325 : Nat := 18446463333172183210
def w326 : Nat := 1080880446444670730
def w327 : Nat := 18374910784321932288
def w328 : Nat := 3689348595698578176
def w329 : Nat := 6125175870115086080
def w330 : Nat := 12295014588323222848
def w331 : Nat := 6151710712083220620
def w332 : Nat := 18442521884630253504
def w333 : Nat := 6151729486811037610
def w334 : Nat := 17361641480329937088
def w335 : Nat := 18446744070840669440
def w336 : Nat := 18446650248717314730
def w337 : Nat := 15408456814864034538
def w338 : Nat := 6151729485384952490
def w339 : Nat := 56076523566916
def w340 : Nat := 4289396616
def w341 : Nat := 23925740955937450
def w342 : Nat := 18446462603027795148
def w343 : Nat := 17361641481390063600
def w344 : Nat := 11596945995831746800
def w345 : Nat := 5787213829741015280
def w346 : Nat := 12297923203170347690
def w347 : Nat := 12297791851617141828
def w348 : Nat := 6147507296309127840
def w349 : Nat := 18446687779567619208
def w350 : Nat := 12297829381041050960
def w351 : Nat := 18446743854660648840
def w352 : Nat := 4222193364565930
def w353 : Nat := 15728880
def w354 : Nat := 6193951373289062640
def w355 : Nat := 12288259088664297420
def w356 : Nat := 18082228416885620720
def w357 : Nat := 67555027902832880
def w358 : Nat := 9838263507123752140
def w359 : Nat := 47851476200849646
def w360 : Nat := 12297829381041706330
def w361 : Nat := 3689348816746228394
def w362 : Nat := 18398892593229332480
def w363 : Nat := 17361641477101322320
def w364 : Nat := 18422818331321958400
def w365 : Nat := 18374966858000018090
def w366 : Nat := 70369817935216880
def w367 : Nat := 4042322160
def w368 : Nat := 18446744073709486080
def w369 : Nat := 4294901760
def w370 : Nat := 18432388629420092040
def w371 : Nat := 71777214294262010
def w372 : Nat := 18379189048490786570
def w373 : Nat := 2863302792
def w374 : Nat := 4222191938480810
def w375 : Nat := 18446462603027764560
def w376 : Nat := 18446556426588323840
def w377 : Nat := 3674993371885220642
def w378 : Nat := 12297829381900372104
def w379 : Nat := 18377781652132396810
def w380 : Nat := 12659530246579202730
def w381 : Nat := 67555025207951440
def w382 : Nat := 9982943851654580874
def w383 : Nat := 13838646915996893196
def w384 : Nat := 12295577548299086498
def w385 : Nat := 768438411859724970
def w386 : Nat := 17365019232399323388
def w387 : Nat := 3377751260921868
def w388 : Nat := 14754017507706719424
def w389 : Nat := 11719107999768421026
def w390 : Nat := 17298044697780879360
def w391 : Nat := 18442240478376099840
def w392 : Nat := 4222124651642880
def w393 : Nat := 17005593210522697964
def w394 : Nat := 18158514784117457148
def w395 : Nat := 6196951989193015040
def w396 : Nat := 18374780672582636970
def w397 : Nat := 48131121517100800
def w398 : Nat := 18229445602091728944
def w399 : Nat := 48037663028718080
def w400 : Nat := 18374687214094254250
def w401 : Nat := 12249791719444316330
def w402 : Nat := 723390733264486410
def w403 : Nat := 15996729581713214668
def w404 : Nat := 17726151576063570160
def w405 : Nat := 6149101243141062400
def w406 : Nat := 18229445395933298688
def w407 : Nat := 18445898553562562304
def w408 : Nat := 277076930264064
def w409 : Nat := 216453157629263616
def w410 : Nat := 1082331758844
def w411 : Nat := 18229722472863562752
def w412 : Nat := 720586978613004810
def w413 : Nat := 18446649520004508160
def w414 : Nat := 18422817605466914560
def w415 : Nat := 18389322083230547712
def w416 : Nat := 14700029562624999168
def w417 : Nat := 14757170958595522764
def w418 : Nat := 12295014450884269376
def w419 : Nat := 17723307023332469482
def w420 : Nat := 15987722382742637772
def w421 : Nat := 6151710713228217548
def w422 : Nat := 12317532931495078640
def w423 : Nat := 18446650207199253840
def w424 : Nat := 6151635618874982400
def w425 : Nat := 12297791851330815044
def w426 : Nat := 18446687779219491016
def w427 : Nat := 6148895929101372620
def w428 : Nat := 12297829380755047492
def w429 : Nat := 12295014588319028480
def w430 : Nat := 12317532928642908400
def w431 : Nat := 6147507297735212960
def w432 : Nat := 6147507296314370800
def w433 : Nat := 18442521883207314160
def w434 : Nat := 6151729483948381450
def w435 : Nat := 12295014591181684640
def w436 : Nat := 6147507297735868330
def w437 : Nat := 12297829381036463370
def w438 : Nat := 17216961133744261256
def w439 : Nat := 18085043208003297440
def w440 : Nat := 18422818334174128640
def w441 : Nat := 18446462599591821312
def w442 : Nat := 13527405908887011328
def w443 : Nat := 12297923206033615530
def w444 : Nat := 18446537661876260044
def w445 : Nat := 13527405906596397056
def w446 : Nat := 13527612318143357474
def w447 : Nat := 12659530243884321290
def w448 : Nat := 17721934949137842160
def w449 : Nat := 11596945993147351280
def w450 : Nat := 12321755117713490090
def w451 : Nat := 1519143629953313322
def w452 : Nat := 15948897016548617898
def w453 : Nat := 1248923529016648362
def w454 : Nat := 18398705680541985450
def w455 : Nat := 24019196592171690
def w456 : Nat := 22518341749965040
def w457 : Nat := 17723342345496887290
def w458 : Nat := 11574427651402629200
def w459 : Nat := 18374966859426103176
def w460 : Nat := 6151729482522296330
def w461 : Nat := 6147507296309783210
def w462 : Nat := 18446687779286928588
def w463 : Nat := 12295014591176441680
def w464 : Nat := 45036686337026810
def w465 : Nat := 6124988953138320640
def w466 : Nat := 18446612720724724940
def w467 : Nat := 3689292522896162816
def w468 : Nat := 1229782940824283818
def w469 : Nat := 361700866969479850
def w470 : Nat := 18442521884628811690
def w471 : Nat := 17723342345328457200
def w472 : Nat := 11574427654097510640
def w473 : Nat := 71777218567274410
def w474 : Nat := 18446650250148948650
def w475 : Nat := 18446650250148904960
def w476 : Nat := 6148820870539182080
def w477 : Nat := 71776995245686920
def w478 : Nat := 18446462601596436480
def w479 : Nat := 68962421576827120
def w480 : Nat := 17577817561837532146
def w481 : Nat := 18446462603027786410
def w482 : Nat := 12297641736783462400
def w483 : Nat := 18442521884617670400
def w484 : Nat := 18445336677345591210
def w485 : Nat := 14757395258394978986
def w486 : Nat := 71777214293606640
def w487 : Nat := 18379189048490131200
def w488 : Nat := 18420003542894575530
def w489 : Nat := 17361641479959390890
def w490 : Nat := 1080880403495653130
def w491 : Nat := 18441958924659370666
def w492 : Nat := 9838263506551089834
def w493 : Nat := 11574427654260697770
def w494 : Nat := 11141290
def w495 : Nat := 47851476185251840
def w496 : Nat := 18446744069425725610
def w497 : Nat := 12288259087233755784

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w0,w305]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w53,w4],[w45,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 10272304543006887566
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,128]
def s1_QM : List Nat := [1,16,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2893606913523066920
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [1,2,4,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,3,2]]
def s2_d_1 : List (List Nat) := [[w172,w173],[w45,w174]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w172,w3,w4],[w45,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [4896]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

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
def s3_d_2 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 769001370403211948
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[2,3,0],true),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_4
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7,9,11],[0,1,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128,512,2048]
def s4_QM : List Nat := [1,2,16,64,256,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3,5,4]]
def s4_d_3 : List (List Nat) := [[w22,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w3,w0,w4,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 1) (nx := s4_x_3) (decHints s4_P 5 [201220]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 1 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 1) (nx := s4_x_4) (decHints s4_P 15 [3760806005334677984,5]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 9114861777597660798
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1],[0,1],[0,1,0],[0],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,64]
def s5_QM : List Nat := [1,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 6 2 4 1365 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,4,8,1,5,3,2,11,6,7,14,17]]
def s5_d_2 : List (List Nat) := [[w172,w53,w4],[w3,w0,w305],[w382,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 3 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w172,w3,w0,w4],[w3,w0,w53,w4],[w45,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 3) (nx := s5_x_2) (decHints s5_P 4 [8448]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 3 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 12 [205163978892336]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 3073753647438899880
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,5,7,9,11,13],[0,1,2,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,128,512,2048,8192]
def s6_QM : List Nat := [1,2,4,16,64,256,1024,4096,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [53216]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 3074879564525873836
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,3,[0,1,2],false),(1085102592571150095,3,[0,1,3],false),(12297829382473034410,5,[1,2,3],false),(14757395258967641292,4,[2,3,0],true)]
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1)]),(2,[(2,0,2)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[2]],[2,3,5,7,9,11,13],[0,1,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128,512,2048,8192]
def s7_QM : List Nat := [1,2,16,64,256,1024,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 9 9 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,3,2,0,7,9,10,13,5,11,12,14,15,17,18,16],[20,4,8,22,23,6,19,28,25,35,36,29]]
def s7_d_2 : List (List Nat) := [[w65,w22,w69],[w3,w383,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w65,w3,w69,w9],[w22,w69,w0,w1],[w384,w0,w4,w1],[w65,w22,w0,w4],[w306,w3,w0,w9],[w385,w3,w0,w9],[w22,w0,w89,w9],[w48,w0,w89,w9],[w307,w3,w0,w9],[w61,w3,w208,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [25941]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 10 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w3,w0,w4,w175,w1],[w65,w3,w69,w4,w1],[w3,w69,w0,w1,w9],[w3,w0,w4,w386,w1],[w387,w3,w0,w4,w1],[w65,w3,w0,w4,w9],[w65,w154,w3,w0,w4],[w306,w3,w0,w4,w1],[w3,w0,w89,w9],[w22,w0,w4,w1,w9],[w22,w0,w4,w1],[w3,w388,w0,w4,w1],[w3,w208,w0,w4,w1],[w3,w208,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 10) (nx := s7_x_3) (decHints s7_P 32 [12714042250262546003,10043504541884002736,859519579]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 14 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w3,w69,w0,w4,w1],[w65,w3,w0,w4,w1],[w3,w0,w89,w4,w1],[w3,w0,w4,w1,w9],[w29,w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 14) (nx := s7_x_4) (decHints s7_P 113 [698076704454896416,87858128402579731,12759033544236404858,364007784579504,4808502096976589571,103964372896551490,34658805584429747,554013127137231121,3145740]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 5 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 5) (nx := s7_x_5) (decHints s7_P 14 [8831947044419623394,59]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 192153727311456972
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,25,29),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,6,11,13,21,25],[0,4,10,18,20,27,29])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,64,2048,8192,2097152,33554432]
def s8_QM : List Nat := [1,16,1024,262144,1048576,134217728,536870912]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 127 6 7 128 34630287489 4398046511103 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_7 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [126944]) s8_cfg (LevelN_nil true s8_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 8 := lowSearch s8_B s8_l_7 (by decide +kernel)

def s9_T : Nat := 2305315235579174910
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11,12],[0,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096]
def s9_QM : List Nat := [1,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 15 12 4 16 18764998447377 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [49120]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 4538571777592016636
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192]
def s10_QM : List Nat := [1,2,256,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [53216]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 16918030148870662856
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s11_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1074687859516641002
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,4,16,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 7957419012188434030
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64]
def s13_QM : List Nat := [1,16,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,1]]
def s13_d_1 : List (List Nat) := [[w389,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w173,w3,w0],[w45,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 1 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [12321]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 2929636260306233512
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,32,128,2048,8192]
def s14_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2016]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 1074934107171647200
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(18446462603027742720,5,[0,1,2,3],false),(71777214294589695,4,[0,2,1,4],false),(6148914691236517205,5,[1,2,3,4],false),(2459565876494606882,5,[2,3,4],false),(6148820867675914240,4,[1,2,3],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(1,1,2)]),(1,[(0,1,2),(1,1,2)]),(2,[]),(3,[]),(0,[]),(1,[]),(0,[(3,1,2),(3,4,3)]),(1,[(3,1,2),(3,4,3)]),(4,[]),(0,[(0,1,2)]),(1,[(0,1,2)]),(5,[]),(6,[]),(0,[(1,1,2)]),(1,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,1,2)]),(7,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[2]],[5,6,9,10,13,14,17,19,21,22,25,26],[1,2,3,4,8,12,16,18,20,24,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,64,512,1024,8192,16384,131072,524288,2097152,4194304,33554432,67108864]
def s15_QM : List Nat := [2,4,8,16,256,4096,65536,262144,1048576,16777216,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 18 18 4095 12 12 4096 (ofL [281543712968705,281543712968705,4097]) (ofL [1152921504606846975,1152921504606846975,16777215]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,5,3,12,8,4,11,20,18,17,19,13,21,0,1,14],[22,23,26,28,6,7,9,10,33,32,36,37,15,16,39,29],[38,25,27]]
def s15_d_3 : List (List Nat) := [[w3,w0,w390,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w308,w3,w0,w9,w2],[w307,w3,w0,w9,w2],[w54,w3,w0,w117,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 1 [8]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w308,w3,w0,w4,w1,w2],[w3,w0,w89,w9,w2],[w3,w0,w117,w1,w9,w2],[w54,w3,w0,w4,w9,w2],[w3,w0,w4,w1,w391,w2],[w392,w3,w0,w4,w1,w2],[w3,w0,w4,w309,w1,w2],[w3,w0,w4,w309,w1],[w29,w176,w3,w0,w1,w2],[w3,w0,w4,w1,w177,w2],[w54,w3,w0,w117,w4,w1],[w3,w0,w4,w103,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 24 [506665964800291512,20057586050733426]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 12 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w3,w0,w89,w4,w1,w2],[w3,w0,w4,w1,w9,w2],[w29,w3,w0,w4,w1,w2],[w3,w0,w117,w4,w1,w2],[w54,w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 12) (nx := s15_x_5) (decHints s15_P 136 [4611775427671149499,7162043577558663712,4657853460774996755,12836861745445058372,3096230466302822,4611734517415871010,2672062378151614384,12826852102705789954,2336044400327930728,2460136057555489346]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 5 = s15_d_6.length := rfl
def s15_d_7 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 5) (nx := s15_x_6) (decHints s15_P 22 [14386922843655968017,1603258539975094]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 12316407014408104684
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 17213583384201326306
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s17_QM : List Nat := [1,4,8,16,256,4096]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 17220338886723170042
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s18_QM : List Nat := [1,4,256,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 12 4 16 18764998447377 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 17216974338191719152
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (71777214294589695,4,[2,4,0,1],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,4,1,3],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
def s19_Z : List SliceD := [(23925738098196565,3,[1,2,4],false),(3689348814741910323,4,[0,2,3,4],false),(71777214294589695,4,[2,4,0,1],false),(18374966859414961920,4,[0,1,2,4],false),(1085102592571150095,4,[0,4,1,3],false)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,5,6,9,11,12,17,18,29,30],[1,2,3,8,10,16,28])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,64,512,2048,4096,131072,262144,536870912,1073741824]
def s19_QM : List Nat := [2,4,8,256,1024,65536,268435456]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 5 5 127 10 7 128 (ofL [72624976668147841,8]) (ofL [1152921504606846975,1023]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[5,4,1,2,3,0,6]]
def s19_d_3 : List (List Nat) := [[w21,w3,w1,w155]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w21,w3,w4,w1,w2],[w3,w0,w1,w2,w155]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 2 [0]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 2 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 2) (nx := s19_x_4) (decHints s19_P 12 [57269379285797]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 769564328946698926
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(14757395258967641292,4,[2,3,0],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[1,2,3,5,7,9,11],[0,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,128,512,2048]
def s20_QM : List Nat := [1,16,64,256,1024,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [992]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 192153864750410476
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (868082074056920076,4,[3,4,0],true) := mkSlice (w := 2) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (13889313184910721216,4,[3,4,0],true) := mkSlice (w := 6) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s21_B s16_B s16_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(2459565876494606882,5,[2,3,4],false),(868082074056920076,4,[3,4,0],true),(1085102592571150095,7,[0,1,3,4],false),(4222189076152335,3,[0,1,4],false),(723401728380766730,5,[1,3,4],false),(13889313184910721216,4,[3,4,0],true),(71777214294589695,4,[0,1,2,4],false),(3689348814741910323,6,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(16557098929935,3,[0,1,3],false),(281470681808895,4,[0,1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_11
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3),(1,2,3)]),(1,[(0,1,2),(1,1,2)]),(2,[]),(0,[]),(3,[]),(1,[(0,1,2)]),(3,[(0,2,3),(1,2,3)]),(4,[]),(5,[]),(6,[]),(1,[(2,1,2),(1,3,0)]),(5,[(2,1,2),(1,3,0)]),(1,[]),(7,[]),(1,[(3,1,2),(1,3,0)]),(8,[(2,2,3)]),(8,[]),(8,[(0,2,3)]),(1,[(2,1,2)]),(9,[]),(3,[(2,2,3),(3,4,1)]),(3,[(3,2,3),(3,4,1)]),(8,[(2,1,3),(1,4,2)]),(8,[(2,1,3),(3,4,2)]),(8,[(0,2,3),(1,2,3)]),(8,[(2,2,3),(1,4,1)]),(10,[]),(1,[(3,1,2),(3,3,0)]),(5,[(0,1,2),(1,1,2)]),(11,[]),(1,[(3,1,2)]),(5,[(2,1,2)]),(0,[(0,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)]),(3,[(1,2,3)]),(0,[(1,2,3)]),(1,[(1,1,2)]),(0,[(2,2,3)]),(8,[(1,2,3)]),(0,[(3,2,3)]),(5,[(3,1,2)]),(8,[(0,1,2)]),(1,[(0,0,1)]),(1,[(2,0,2)]),(5,[(0,1,2)]),(3,[(1,2,3),(0,4,0)]),(3,[(0,2,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[3]],[2,3,5,6,9,11,13,15,17,19,21,23,25],[1,4,8,10,14,16,18,22,24,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,64,512,2048,8192,32768,131072,524288,2097152,8388608,33554432]
def s21_QM : List Nat := [2,16,256,1024,16384,65536,262144,4194304,16777216,134217728,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 48 48 8191 13 13 8192 (ofL [4504149450301441,144132782409646112,68727866368]) (ofL [1152921504606846975,1152921504606846975,562949953421311]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[13,2,12,16,3,19,4,7,36,29,8,9,18,37,39,0],[35,15,32,38,40,5,1,33,6,17,48,50,30,52,53,49],[51,24,26,44,110,58,76,81,27,54,55,65,66,74,78,79],[83,94,104,31,72,75,80,103,34,112,118,57,59,124,126,14],[69,70,20,73,77,82,87,90,91,92,95,96,98,41,43,115],[143,47,60,61,64,71,128,144,67,84,85,86,89,93,100,101],[102,106,107,108,109,56,170,161,163,178,42,111,117,141,142,125],[129,130,131,21,25,68,97,105,171,173,182,113,121,122,136,137],[46,63,88,99,169,160,167,172,205,220,221,114,225,116,123,236],[127,133,134,135,138,140,254,255,256,147,148,149,261,262,154,155],[266,151,156,62,10,11,22,23,146,28,166,197,203,207,209,200],[201,216,211,229,230,217,231,233,235,45,238,190,132,139,192,184],[234,191,174,198,150,195,263,199,196,267,258,260,153,264,152,157],[181]]
def s21_d_2 : List (List Nat) := [[w3,w393,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 1 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w310,w0,w36,w14],[w311,w3,w36,w14],[w3,w0,w394,w14],[w90,w312,w33,w14],[w3,w156,w157,w33],[w3,w156,w313,w14],[w42,w3,w312,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 1) (nx := s21_x_2) (decHints s21_P 1 [251]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 7 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w31,w70,w45,w0,w2],[w70,w45,w0,w33,w14],[w70,w45,w0,w1,w14],[w70,w45,w0,w14],[w42,w45,w3,w0,w1],[w42,w45,w3,w0,w33],[w42,w45,w3,w0,w14],[w395,w3,w0,w4,w14],[w314,w158,w0,w1,w2],[w3,w315,w4,w80,w2],[w3,w0,w316,w80,w2],[w3,w0,w4,w396,w2],[w3,w57,w4,w80,w2],[w3,w0,w71,w80,w2],[w397,w3,w0,w4,w14],[w209,w3,w57,w4,w2],[w209,w3,w0,w71,w2],[w3,w36,w33,w24,w14],[w159,w3,w36,w1,w14],[w3,w139,w1,w2,w11],[w3,w139,w1,w24,w2],[w31,w317,w3,w36,w2],[w159,w3,w398,w1,w2],[w310,w0,w36,w1,w2],[w3,w0,w318,w36,w14],[w3,w0,w140,w319,w2],[w141,w3,w0,w140,w14],[w3,w0,w36,w320,w14],[w3,w36,w33,w118,w14],[w321,w3,w0,w36,w14],[w42,w3,w0,w36,w1],[w3,w36,w33,w14,w178],[w42,w3,w0,w36,w33],[w42,w3,w0,w36,w14],[w3,w0,w139,w2,w14],[w3,w57,w322,w1,w2],[w31,w3,w0,w139,w2],[w399,w3,w0,w4,w14],[w70,w90,w0,w4,w14],[w42,w3,w0,w4,w14],[w42,w3,w160,w4,w1],[w42,w3,w156,w4,w1],[w42,w3,w0,w157,w1],[w173,w90,w0,w33,w14],[w3,w0,w4,w400,w14],[w311,w3,w0,w4,w14],[w3,w160,w4,w33,w14],[w3,w0,w157,w33,w14],[w42,w3,w160,w4,w33],[w42,w3,w156,w4,w33],[w42,w3,w0,w157,w33],[w401,w3,w0,w4,w14],[w42,w3,w160,w4,w14],[w42,w3,w156,w4,w14],[w42,w3,w0,w157,w14],[w42,w3,w0,w313,w14],[w42,w173,w3,w0,w14],[w42,w104,w3,w0,w14],[w42,w3,w57,w4,w2],[w31,w3,w179,w103,w1],[w42,w3,w179,w4,w1],[w42,w3,w0,w71,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 16 [886118134866230091,66494323640519772]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 62 = s21_d_4.length := by decide +kernel
def s21_d_5_0 : List (List Nat) := [[w70,w45,w0,w33,w1,w2],[w70,w45,w0,w1,w2],[w31,w45,w3,w0,w33,w2],[w45,w3,w0,w33,w1,w14],[w45,w3,w0,w33,w14],[w31,w45,w3,w0,w1,w14],[w31,w402,w3,w0,w1,w2],[w31,w45,w3,w57,w1,w2],[w31,w54,w45,w3,w0,w1],[w44,w158,w0,w4,w1,w14],[w323,w3,w0,w4,w14],[w91,w3,w403,w4,w1,w2],[w91,w3,w0,w404,w1,w2],[w405,w3,w0,w4,w1,w14],[w91,w3,w142,w4,w1,w2],[w91,w3,w0,w103,w1,w2],[w44,w324,w0,w4,w1,w2],[w44,w3,w315,w4,w1,w2],[w44,w3,w0,w316,w1,w2],[w210,w3,w0,w4,w80,w2],[w119,w3,w0,w4,w1,w325],[w44,w326,w3,w0,w1,w2],[w44,w3,w0,w4,w80,w14],[w326,w3,w0,w1,w80,w2],[w3,w0,w4,w1,w325,w14],[w31,w3,w0,w4,w80,w2],[w44,w90,w0,w4,w1,w2],[w119,w3,w0,w4,w143,w2],[w119,w90,w0,w4,w1,w2],[w44,w3,w0,w4,w143,w14],[w3,w0,w4,w143,w2,w14],[w3,w0,w4,w143,w14],[w44,w3,w0,w4,w33,w14],[w44,w54,w3,w0,w4,w14],[w44,w90,w0,w4,w1,w14],[w44,w3,w57,w4,w1,w2],[w44,w3,w0,w71,w1,w2],[w44,w3,w142,w4,w1,w2],[w44,w3,w0,w103,w1,w2],[w31,w209,w3,w0,w4,w2],[w44,w54,w3,w142,w4,w1],[w44,w54,w3,w0,w103,w1],[w3,w36,w33,w1,w24,w2],[w3,w36,w1,w24,w2,w14],[w31,w3,w36,w1,w24,w2],[w31,w3,w36,w1,w2,w11],[w159,w3,w36,w1,w2],[w141,w3,w0,w406,w1,w2],[w3,w0,w318,w36,w1,w2],[w3,w0,w36,w1,w407,w2],[w408,w3,w0,w36,w1,w2],[w409,w3,w0,w36,w1,w2],[w141,w3,w0,w140,w1,w2],[w3,w0,w140,w36,w2,w14],[w31,w3,w0,w140,w36,w2],[w3,w0,w36,w1,w319,w2],[w410,w3,w0,w36,w1,w2],[w3,w0,w36,w320,w1,w2],[w141,w3,w0,w36,w1,w14],[w141,w54,w3,w0,w36,w1],[w3,w36,w33,w1,w118,w2],[w321,w3,w0,w36,w1,w2],[w31,w3,w0,w36,w33,w2],[w3,w0,w36,w33,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 62) (nx := s21_x_4) (decHints s21_P 178 [15045042797722324916,3174188757180986830,4349434964416904055,839632635883346924,15545101550858470082,13839291999699008783,7502840805699490042,17328642660511015183,17748413585846913824,7728444206925958033,17432119078043847949,3558108765856149859,17424955939807670547,3575073748380898931,1118006997981531958,17677001107876679960,8012294630522426294,4306374922775407964,1080548771926262]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_1 : List (List Nat) := [[w3,w0,w36,w33,w14],[w3,w36,w1,w2,w14,w178],[w3,w0,w411,w36,w1,w2],[w31,w3,w0,w36,w1,w14],[w31,w3,w57,w36,w1,w2],[w31,w3,w0,w211,w1,w2],[w31,w3,w0,w322,w1,w2],[w3,w0,w139,w36,w1,w2],[w3,w0,w139,w1,w2],[w31,w54,w3,w0,w36,w1],[w3,w0,w4,w33,w24,w14],[w3,w0,w4,w327,w2,w14],[w159,w3,w0,w4,w1,w14],[w31,w317,w3,w0,w4,w2],[w31,w70,w3,w0,w4,w2],[w70,w3,w0,w4,w33,w14],[w70,w3,w0,w4,w1,w14],[w70,w3,w0,w4,w14],[w3,w0,w4,w33,w118,w14],[w42,w3,w0,w4,w1,w2],[w42,w3,w0,w4,w1,w14],[w42,w3,w0,w4,w1],[w90,w3,w0,w4,w33,w14],[w119,w3,w0,w4,w33,w14],[w3,w0,w4,w33,w14,w178],[w328,w3,w0,w4,w33,w14],[w42,w3,w0,w4,w33,w14],[w42,w3,w0,w4,w33],[w42,w3,w0,w4,w14],[w3,w57,w4,w1,w2,w14],[w3,w0,w71,w1,w2,w14],[w31,w54,w3,w0,w4,w14],[w144,w3,w0,w4,w2,w14],[w144,w3,w142,w4,w1,w2],[w144,w3,w0,w103,w1,w2],[w412,w144,w3,w0,w1,w2],[w31,w144,w3,w0,w4,w2],[w31,w3,w57,w211,w1,w2],[w31,w54,w3,w57,w4,w2],[w31,w3,w142,w4,w1,w2],[w3,w179,w103,w1,w2],[w31,w54,w3,w179,w4,w1],[w31,w54,w3,w0,w71,w2],[w314,w3,w0,w1,w2],[w31,w3,w0,w103,w1,w2],[w31,w42,w3,w0,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 62) (nx := s21_x_4) (decHints s21_P 179 [5579041258207931579,12823116807108795756,1572098062408704797,4332277090057517375,4574644038420776902,4459120052109704650,5832356257167629679,17433434209095842635,17712216491685530443,17322306228423707394,12751873012038693040,3445534223668948080,17363284019412590832,8120261784750719479,3401053690863795516,4597309341266957044,7477489072071569420,1202955206260244348,17977315229533736828,6166827771964698482,4679443260076265739,1115928415210502085,11]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5 : List (List Nat) := (s21_d_5_0 ++ s21_d_5_1)
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append s21_l_5_0 s21_l_5_1)
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 110 = s21_d_5.length := by decide +kernel
def s21_d_6_0 : List (List Nat) := [[w45,w3,w0,w33,w1,w2],[w45,w3,w0,w1,w2,w14],[w31,w45,w3,w0,w1,w2],[w44,w158,w0,w4,w1,w2],[w323,w3,w0,w4,w1,w2],[w91,w3,w0,w4,w1,w2,w413],[w3,w0,w4,w1,w414,w2],[w210,w3,w0,w4,w1,w2],[w329,w158,w3,w0,w4,w1,w2],[w329,w3,w0,w4,w1,w2],[w91,w3,w0,w4,w1,w2,w14],[w91,w3,w0,w4,w2,w14],[w31,w91,w3,w0,w4,w2],[w31,w158,w3,w0,w4,w1,w2],[w210,w44,w3,w0,w4,w1,w2],[w44,w3,w0,w4,w1,w80,w2],[w3,w0,w4,w1,w80,w2],[w119,w44,w3,w0,w4,w1,w2],[w119,w3,w0,w4,w1,w2],[w44,w3,w0,w4,w143,w1,w2],[w3,w0,w4,w143,w1,w2],[w44,w3,w0,w4,w33,w1,w2],[w44,w3,w0,w4,w1,w2,w14],[w44,w3,w0,w4,w1,w14],[w44,w31,w3,w0,w4,w1,w2],[w44,w54,w3,w0,w4,w1,w2],[w44,w54,w3,w0,w4,w1],[w3,w36,w1,w24,w2],[w3,w0,w140,w36,w1,w2],[w141,w3,w0,w36,w1,w2],[w3,w0,w36,w33,w1,w2],[w3,w0,w36,w1,w2,w14],[w31,w3,w0,w36,w1,w2],[w3,w0,w4,w33,w1,w24,w2],[w3,w0,w4,w1,w24,w2,w14],[w31,w3,w0,w4,w1,w24,w2],[w31,w3,w0,w4,w1,w2,w11],[w3,w0,w4,w327,w1,w2],[w159,w3,w0,w4,w1,w2],[w3,w0,w4,w1,w415,w2],[w3,w416,w0,w4,w1,w2],[w76,w3,w0,w4,w1,w2,w14],[w31,w21,w3,w0,w4,w1,w2],[w70,w3,w0,w4,w33,w1,w2],[w70,w3,w0,w4,w1,w2],[w3,w0,w4,w33,w1,w118,w2],[w31,w3,w0,w4,w33,w2],[w3,w0,w4,w33,w1,w2,w14],[w3,w0,w4,w33,w1,w14],[w3,w0,w4,w33,w14],[w90,w3,w0,w4,w1,w2,w14],[w90,w3,w0,w4,w1,w2],[w119,w3,w0,w4,w1,w2,w14],[w3,w0,w4,w1,w2,w14,w178],[w328,w3,w0,w4,w1,w2,w14],[w31,w3,w0,w4,w1,w2,w14],[w31,w3,w0,w4,w1,w14],[w31,w324,w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 110) (nx := s21_x_5) (decHints s21_P 1091 [5166890623880113015,18208265641546021755,11885213598854471076,9524702382474311771,3403644634243604772,12297313239629495773,801573162101462508,1979195454939865521,17796588812462951195,8865618380336285252,13238207961053409555,3351945386698510458,10765117348230902916,76846564244698142,13222568944135898675,9994317244718412216,3463567424152967428,265782774145044579,10376418579511473216,14486027144512117504,12876989702803667210,145311475047596578,13227072702721819168,10415387720073900472,17352924213132759544,11188647164715610065,2445790162949805118,9629247294081557023,3245199807915228719,6210766852245565323,3136910676849471333,8897159698496658219,12768047628214893376,649719210730477066,16086784870008769853,18215886407584744451,4901271615507990528,2500263348041541704,2251941601361054130,17506045599133148633,4614378170430036482,13987919798794145572,1166399438879169420,18162792115831117390,17372303377328639952,2257182073949462514,5864798266891383283,6184848765916213521,6148397631350440437,10111412596955766095,17362333233983556642,10094075567584121333,13912054746162185612,17739491324003036952,8586871415618906994,16987843046036483859,13386267048426779775,11307963552098018556,12838395718845775439,17380434945021900211,9180574848441331972,5693664272494584567,14633881639898447583,1230150315272156191,18434734193849086827,1962234624944471943,2519410015192619883,1509866532769181547,15056183825564498815,1238826415864041235,1373794828045455539,12339875160579518257,6221178708880894724,12988856546173845985,7013600738231312689,12803928451632345862,17501387372142973201,4806482280344026912,10454373577585144289,12685254882692709177,7355879073773642033,1635105861066273553,4686893966733461761,3460276642739323131,13349953817271427857,11024896446865849015,3527796217417280427,7196862100143273055,10410566482848635792,17631788187057194815,8072353026784096264,5434877617848131079,13456881859530542011,9652541520099628532,7201497137285019467,8576066916583915628,11957777834991672176,14456822600790444184,5068065881292830203,5716466692822418584,4551779322885539973,1418721319444040159,5709178058349015887,5904383708575245300,14367521691927273225,19455889424944899,17040318677870820447,2224]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := [[w144,w3,w0,w4,w1,w2],[w31,w3,w0,w57,w4,w1,w2],[w31,w3,w57,w4,w1,w2],[w3,w57,w4,w1,w2],[w31,w3,w417,w4,w1,w2],[w31,w3,w0,w71,w1,w2],[w3,w0,w71,w1,w2],[w31,w54,w3,w0,w4,w1,w2],[w31,w54,w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 110) (nx := s21_x_5) (decHints s21_P 197 [6800248941782832025,17359609940461335653,1222160084446779768,12714012983497372523,63243992230027009,17910551591051591697,75257282648082182,1276156676139552539,12835284158656808190,1112391785604279041,534550674956550151,792868763552419584,17293935829262266382,1992300289771315,14996516646282113903,6403590414442486008,17308442080873328942,17853798464215269206,16785005904447630182,1869168934256576095,8164923831272567455]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6 : List (List Nat) := (s21_d_6_0 ++ s21_d_6_1)
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append s21_l_6_0 s21_l_6_1)
def s21_x_6 := toC16 s21_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_6 : 67 = s21_d_6.length := by decide +kernel
def s21_d_7 : List (List Nat) := [[w45,w3,w0,w1,w2],[w91,w3,w0,w4,w1,w2],[w44,w3,w0,w4,w1,w2],[w3,w0,w36,w1,w2],[w3,w0,w4,w1,w24,w2],[w76,w3,w0,w4,w1,w2],[w3,w0,w4,w33,w1,w2],[w3,w0,w4,w1,w2,w14],[w31,w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 67) (nx := s21_x_6) (decHints s21_P 462 [13106211888721438310,16299177773693453519,4335845233014762034,15844825618655740239,1223501761661255247,3324540928745501168,17748682313076483747,1145220512802999697,17658436764860040640,3617284957679525728,17502023013165163059,6133722507255165747,2179284536343222543,3688978343464198706,4472887051506563793,18213457522312221974,3391513568383819168,7003434026344259856,1400356783299580241,3561850197652041489,11457490629306822958,17849488802288484020,1139679515581610849,5834335266151269390,17511718830120247161,17946489098210292002,8576268166958279669,15866072321247116432,7857444150082269437,9634804558005519097,6864884483830074459,9952780320601554825,13006909398856298783,11597813257417840051,13217848332400013115,16551101310184992563,2301609182483536742,4590003498187215600,566535311587128061,17514006111735548924,4163209558553538418,7833819057018074627,13165631244800584966,2235768997695500728,15616265802425432247,6704936030938298553,8578248346260910187,5727960169333640048,94307824]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 9 = s21_d_7.length := rfl
def s21_d_8 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 9) (nx := s21_x_7) (decHints s21_P 36 [1221685441533985347,14080053187776891588,14260233650530630706,228786126]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 2304189318492200954
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096]
def s22_QM : List Nat := [1,4,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [53216]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 67253801982029562
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,3,4,6,10,11,13,14,19,21,22],[0,2,8,12,20,27])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,64,1024,2048,8192,16384,524288,2097152,4194304]
def s23_QM : List Nat := [1,4,256,4096,1048576,134217728]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 11 6 64 (ofL [18300341342965825,1]) (ofL [1152921504606846975,63]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [126944]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 1076060075798228720
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[4,6,9,10,13,14,18,21,22,25],[0,2,8,12,20,29])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,64,512,1024,8192,16384,262144,2097152,4194304,33554432]
def s24_QM : List Nat := [1,4,256,4096,1048576,536870912]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_7 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [114656]) s24_cfg (LevelN_nil true s24_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 1152376138517843966
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s25_QM : List Nat := [1,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2784]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 288230290319474668
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(2459565876494606882,5,[2,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,6,[0,3,4,2],false),(361700864190383365,5,[1,3,4],false),(723401728380766730,5,[1,3,4],false),(5787213827046133840,4,[1,3,4],false),(3472328296227680304,4,[0,3,4],false),(17361641481138401520,5,[0,1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,2),(1,3,0)]),(1,[]),(1,[(0,2,3),(1,2,3)]),(2,[(0,2,3),(1,2,3)]),(3,[(0,1,2),(1,1,2)]),(0,[(2,1,2)]),(1,[(2,2,3),(1,4,0)]),(3,[]),(4,[(2,1,2),(1,3,0)]),(5,[(2,1,2)]),(6,[]),(7,[]),(4,[]),(2,[(0,2,3)]),(1,[(0,2,3)]),(2,[]),(3,[(0,1,2)]),(8,[]),(1,[(2,2,3)]),(1,[(3,2,3)]),(2,[(1,2,3)]),(1,[(1,2,3)]),(3,[(1,1,2)]),(2,[(2,2,3)]),(3,[(2,1,2)]),(4,[(2,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[],[3]],[2,5,6,9,11,12,17,19,20,24,25],[1,4,27,28,29])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,32,64,512,2048,4096,131072,524288,1048576,16777216,33554432]
def s26_QM : List Nat := [2,16,134217728,268435456,536870912]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 26 26 31 11 5 32 1162219258676257 36028797018963967 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[1,7,12,15,26,16,2,17,18,24,13,20,3,27,29,5],[6,14,21,23,4,28,22,30,31,8,32,34,19,35,37,0],[39,9,10,11,25,33,41]]
def s26_d_3 : List (List Nat) := [[w3,w160,w4,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w3,w57,w4,w33,w2],[w42,w3,w0,w4,w1],[w42,w3,w0,w4,w33],[w42,w3,w0,w4,w14],[w3,w57,w71,w1,w2],[w3,w57,w211,w1,w2],[w31,w3,w142,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 1) (nx := s26_x_3) (decHints s26_P 2 [1220]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 7 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w31,w3,w0,w4,w33,w2],[w3,w0,w4,w33,w1,w14],[w3,w0,w4,w33,w14],[w31,w3,w0,w4,w1,w14],[w31,w3,w57,w4,w1,w2],[w3,w57,w4,w1,w2],[w31,w3,w0,w71,w1,w2],[w31,w54,w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 7) (nx := s26_x_4) (decHints s26_P 45 [1953267130273216004,5406074008843805110,5430034154726928731,14250774448269122379,276162786670534]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 8 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w3,w0,w4,w33,w1,w2],[w3,w0,w4,w1,w2,w14],[w31,w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 8) (nx := s26_x_5) (decHints s26_P 113 [11747270442013341370,2820068195402431083,885716826007324743,8866315578776451851,12807035782254758704,4299578834370607899,9454052890872912956,9201436341183492352,9838970161705688183,12410585669426514827,188]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 3 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 3) (nx := s26_x_6) (decHints s26_P 23 [14320245655077632,61831222244064784]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 6151710713513172424
def s27_R : List Nat := [0,1,2,3,4,5]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3472328296227680304,6,[4,3,0,5],false) := mkSlice (w := 4) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (1095216660735,6,[1,0,2,5],false) := mkSlice (w := 0) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (16492674420480,4,[0,5,1],true) := mkSlice (w := 8) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (3689348814741910323,8,[4,3,2,0,5],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (225176545447116,6,[2,3,0,5],false) := mkSlice (w := 2) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (216176080698999552,4,[0,5,4],true) := mkSlice (w := 8) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (71777214294589695,8,[1,4,0,5,2],false) := mkSlice (w := 0) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (876173328588,5,[0,2,5],false) := mkSlice (w := 2) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,4,3,2,5],false) := mkSlice (w := 0) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (71776119077928960,6,[1,0,5,2],false) := mkSlice (w := 16) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (281470681808895,9,[1,3,2,0,5],false) := mkSlice (w := 0) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (13511005043687472,4,[4,0,5],false) := mkSlice (w := 4) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (217020518514230019,7,[4,3,0,5],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (263882790727680,4,[0,5,1],true) := mkSlice (w := 12) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (16557098929935,7,[1,3,0,5],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (14757170082422194176,6,[2,3,0,5],false) := mkSlice (w := 18) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SliceProp true s27_R s27_T (3689292520605548544,6,[3,2,0,5],false) := mkSlice (w := 16) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_17 : SliceProp true s27_R s27_T (13245679143948,5,[0,3,5],false) := mkSlice (w := 2) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_18 : SliceProp true s27_R s27_T (14355223815585792,4,[0,5,2],false) := mkSlice (w := 16) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_19 : SliceProp true s27_R s27_T (17361641481138401520,7,[1,4,3,0,5],false) := mkSlice (w := 4) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_20 : SliceProp true s27_R s27_T (4294967295,6,[1,4,3,2,0],false) := mkSlice (w := 0) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_21 : SliceProp true s27_R s27_T (868068828377776128,5,[0,3,5],false) := mkSlice (w := 18) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_22 : SliceProp true s27_R s27_T (3458817291183992832,4,[0,5,4],true) := mkSlice (w := 12) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_23 : SliceProp true s27_R s27_T (1085102592571150095,8,[1,4,3,0,5],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_24 : SliceProp true s27_R s27_T (18446462603027742720,8,[1,3,2,0,5],false) := mkSlice (w := 16) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_25 : SliceProp true s27_R s27_T (217017207094444032,5,[0,3,5],false) := mkSlice (w := 16) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_26 : SliceProp true s27_R s27_T (67553994426286080,4,[1,0,5],false) := mkSlice (w := 20) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_27 : SliceProp true s27_R s27_T (3472275313511104512,4,[3,0,5],false) := mkSlice (w := 20) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(3472328296227680304,6,[4,3,0,5],false),(1095216660735,6,[1,0,2,5],false),(16492674420480,4,[0,5,1],true),(3689348814741910323,8,[4,3,2,0,5],false),(225176545447116,6,[2,3,0,5],false),(216176080698999552,4,[0,5,4],true),(71777214294589695,8,[1,4,0,5,2],false),(876173328588,5,[0,2,5],false),(6148914691236517205,6,[1,4,3,2,5],false),(71776119077928960,6,[1,0,5,2],false),(281470681808895,9,[1,3,2,0,5],false),(13511005043687472,4,[4,0,5],false),(217020518514230019,7,[4,3,0,5],false),(263882790727680,4,[0,5,1],true),(16557098929935,7,[1,3,0,5],false),(14757170082422194176,6,[2,3,0,5],false),(3689292520605548544,6,[3,2,0,5],false),(13245679143948,5,[0,3,5],false),(14355223815585792,4,[0,5,2],false),(17361641481138401520,7,[1,4,3,0,5],false),(4294967295,6,[1,4,3,2,0],false),(868068828377776128,5,[0,3,5],false),(3458817291183992832,4,[0,5,4],true),(1085102592571150095,8,[1,4,3,0,5],false),(18446462603027742720,8,[1,3,2,0,5],false),(217017207094444032,5,[0,3,5],false),(67553994426286080,4,[1,0,5],false),(3472275313511104512,4,[3,0,5],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_27
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3),(1,2,3)]),(1,[]),(2,[]),(3,[(0,3,4),(1,3,4)]),(4,[(0,2,3),(1,2,3)]),(5,[]),(6,[(0,2,3),(1,2,3)]),(7,[(0,0,2),(1,0,2)]),(8,[(1,2,3)]),(9,[(0,1,2),(1,1,2)]),(9,[(3,1,2),(3,4,3)]),(7,[(1,0,2)]),(10,[(0,3,4),(1,3,4)]),(10,[]),(6,[(3,2,3),(3,5,4)]),(7,[(3,0,2),(3,3,1)]),(11,[]),(12,[]),(12,[(0,2,3),(1,2,3)]),(8,[(3,1,4),(1,2,4)]),(13,[]),(14,[]),(8,[(0,1,4),(1,5,0)]),(14,[(0,2,3),(1,2,3)]),(15,[(0,2,3),(1,2,3)]),(8,[(2,2,4)]),(8,[(2,3,4)]),(16,[(0,2,3),(1,2,3)]),(17,[]),(7,[(3,0,2)]),(9,[]),(18,[]),(0,[(1,2,3),(0,4,0)]),(12,[(1,2,3),(0,4,0)]),(4,[]),(19,[(0,3,4),(1,3,4)]),(7,[(2,0,2),(3,3,1)]),(12,[(2,2,3),(3,4,1)]),(7,[(0,0,2)]),(0,[]),(12,[(3,2,3),(3,4,1)]),(8,[]),(20,[]),(8,[(1,0,1)]),(3,[(2,3,4),(1,3,4)]),(8,[(2,0,3)]),(3,[]),(4,[(3,2,3)]),(3,[(1,3,4)]),(12,[(2,2,3),(1,2,3)]),(4,[(1,2,3)]),(16,[(1,2,3)]),(21,[(1,0,2)]),(7,[(2,0,2)]),(22,[]),(3,[(2,3,4),(1,5,1)]),(3,[(3,3,4)]),(0,[(2,2,3)]),(12,[(2,2,3),(3,2,3)]),(17,[(2,0,2)]),(12,[(2,2,3)]),(7,[]),(12,[(2,2,3),(1,4,1)]),(17,[(2,0,2),(1,3,1)]),(0,[(3,2,3)]),(4,[(2,2,3)]),(9,[(2,1,2)]),(23,[(0,3,4),(1,3,4)]),(24,[]),(20,[(1,2,4)]),(25,[(2,0,2),(1,3,1)]),(9,[(0,1,2)]),(6,[(2,2,3),(1,2,3)]),(23,[]),(20,[(1,2,3)]),(6,[(3,3,4),(3,2,3)]),(6,[]),(6,[(2,2,3),(3,2,3)]),(19,[]),(6,[(1,2,3)]),(20,[(2,2,4)]),(26,[]),(23,[(2,2,4),(1,3,4)]),(6,[(1,2,3),(3,2,3)]),(23,[(1,3,4),(0,2,4)]),(23,[(1,3,4),(3,5,2)]),(9,[(3,1,2)]),(9,[(1,1,2)]),(6,[(3,2,3)]),(23,[(3,3,4),(3,5,2)]),(6,[(2,2,3),(3,5,4)]),(23,[(2,2,3),(2,3,4)]),(23,[(2,3,4),(0,2,3)]),(6,[(0,2,3)]),(23,[(2,2,4),(1,5,3)]),(23,[(2,2,3),(0,2,4)]),(23,[(0,2,4),(2,2,4)]),(8,[(0,1,4)]),(27,[]),(25,[]),(8,[(3,1,4)]),(8,[(1,3,4)]),(8,[(3,0,1)]),(8,[(3,2,3)]),(24,[(1,3,4),(0,3,4)]),(10,[(0,3,4)]),(8,[(1,2,4)]),(20,[(3,1,4)]),(21,[(0,0,2),(1,0,2)]),(0,[(0,2,3)]),(12,[(0,2,3)]),(20,[(3,2,3)]),(25,[(3,0,2),(1,3,1)]),(20,[(3,1,4),(1,2,4)]),(10,[(2,3,4)]),(14,[(3,2,3),(3,4,1)]),(14,[(2,2,3)]),(10,[(2,3,4),(1,3,4)]),(21,[]),(0,[(1,2,3)]),(12,[(1,2,3)]),(16,[]),(10,[(1,3,4)]),(19,[(3,3,4)]),(23,[(1,3,4),(2,2,3)]),(19,[(1,3,4)]),(7,[(2,0,2),(1,3,1)]),(6,[(2,2,3),(1,5,4)]),(6,[(3,2,3),(1,5,4)]),(23,[(3,3,4)]),(20,[(2,3,4)]),(20,[(1,3,4)]),(23,[(2,3,4),(3,5,2)]),(17,[(3,0,2)]),(23,[(2,2,3),(1,5,4)]),(3,[(2,3,4)]),(3,[(0,3,4)]),(15,[]),(23,[(2,3,4),(1,3,4)]),(15,[(1,2,3)]),(23,[(2,3,4),(3,3,4)]),(19,[(2,3,4)]),(23,[(2,3,4),(1,5,2)]),(20,[(1,0,1)]),(20,[(2,0,3)]),(24,[(2,3,4)]),(23,[(0,3,4)]),(19,[(0,3,4)]),(23,[(2,3,4)]),(23,[(1,3,4)]),(14,[(2,2,3),(1,2,3)]),(25,[(2,0,2)]),(25,[(3,0,2)]),(6,[(2,2,3)]),(24,[(0,3,4)]),(10,[(3,3,4)]),(23,[(2,2,4)]),(23,[(0,2,4)]),(24,[(2,3,4),(0,3,4)]),(3,[(2,3,4),(0,3,4)]),(12,[(2,2,3),(0,2,3)]),(10,[(2,3,4),(0,3,4)]),(6,[(2,2,3),(0,2,3)]),(23,[(0,3,4),(3,5,2)]),(6,[(0,2,3),(3,5,4)]),(24,[(2,3,4),(1,5,1)]),(14,[(1,2,3)]),(24,[(1,3,4),(2,3,4)]),(3,[(1,3,4),(0,5,0)]),(24,[(1,3,4)]),(10,[(1,3,4),(0,5,0)]),(23,[(0,2,3),(1,3,4)]),(6,[(0,2,4),(1,2,3)]),(14,[(0,1,2),(1,2,3)]),(14,[(2,1,3),(1,2,3)]),(23,[(1,3,4),(0,5,2)]),(6,[(1,2,3),(0,5,4)]),(14,[(1,2,3),(0,4,1)]),(14,[(1,2,3),(3,4,1)]),(6,[(3,3,4),(1,2,3)]),(6,[(3,2,4),(2,5,3)]),(24,[(2,3,4),(1,5,2)]),(10,[(2,3,4),(1,5,2)]),(10,[(2,3,4),(1,5,1)]),(14,[(2,2,3),(1,4,1)]),(3,[(2,3,4),(3,5,1)]),(3,[(2,3,4),(3,3,4)]),(24,[(3,3,4),(2,3,4)]),(10,[(2,3,4),(3,3,4)]),(6,[(3,2,4),(2,2,3)]),(6,[(0,2,4),(2,5,3)]),(9,[(2,1,2),(3,4,3)]),(6,[(2,2,3),(0,2,4)]),(23,[(0,2,4),(1,5,3)]),(6,[(3,3,4),(1,5,2)]),(23,[(2,2,3)]),(6,[(3,3,4),(0,3,4)]),(6,[(0,2,4),(1,5,3)]),(6,[(0,3,4),(1,5,2)]),(6,[(0,3,4),(3,5,2)]),(6,[(0,2,4),(3,3,4)]),(23,[(0,2,3),(2,2,4)]),(23,[(2,3,4),(0,5,2)]),(6,[(3,3,4),(3,5,2)]),(23,[(2,2,4),(3,5,3)]),(10,[(0,3,4),(1,1,3)]),(10,[(1,1,3),(1,3,4)]),(10,[(2,3,4),(1,1,3)]),(10,[(2,3,4),(1,1,4)]),(10,[(1,1,3),(1,1,2)]),(10,[(3,3,4),(1,5,1)]),(10,[(1,1,4),(0,5,3)]),(10,[(1,1,3),(2,5,4)]),(10,[(3,1,4),(1,5,3)]),(10,[(3,1,4),(3,5,3)]),(10,[(3,1,3),(1,3,4)]),(10,[(2,3,4),(3,1,4)]),(10,[(0,3,4),(1,5,1)]),(10,[(0,3,4),(1,1,2)]),(10,[(1,1,2),(1,3,4)]),(10,[(1,3,4),(1,5,1)]),(10,[(1,3,4),(2,5,1)]),(24,[(3,3,4)]),(10,[(2,3,4),(3,5,1)]),(10,[(2,3,4),(1,1,2)]),(23,[(0,2,3)]),(6,[(0,2,4)]),(6,[(3,3,4)]),(10,[(1,1,3)]),(10,[(3,1,3)]),(10,[(1,1,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[0,1,2,3,4,3,2,1,0]],[3,6,7,8,11,12,15,17,19,21,22,25,26,28,31,34,35,38,42,46,48,49,50,52,56,58,60],[0,1,2,4,5,9,13,16,18,20,32,33,36,39,40,41,43,44,47,53,57,59,61,63])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,64,128,256,2048,4096,32768,131072,524288,2097152,4194304,33554432,67108864,268435456,2147483648,17179869184,34359738368,274877906944,4398046511104,70368744177664,281474976710656,562949953421312,1125899906842624,4503599627370496,72057594037927936,288230376151711744,1152921504606846976]
def s27_QM : List Nat := [1,2,4,16,32,512,8192,65536,262144,1048576,4294967296,8589934592,68719476736,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,140737488355328,9007199254740992,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 231 231 16777215 27 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,16777217]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[5,41,16,34,78,42,76,17,39,61,28,73,30,8,2,46],[1,54,53,153,60,11,79,50,148,6,18,38,7,43,67,125],[12,149,48,21,120,141,3,13,68,4,110,74,135,93,65,98],[103,146,136,35,122,114,147,87,9,57,119,24,123,66,14,89],[139,90,99,64,20,106,105,100,0,77,101,137,183,51,117,121],[23,69,88,145,104,166,71,169,15,72,241,10,256,257,140,25],[33,255,109,359,45,231,29,81,138,154,44,52,129,233,240,360],[31,40,47,55,239,244,253,254,261,262,22,339,367,82,85,143],[160,232,238,242,299,290,291,314,353,62,115,127,186,188,235,243],[268,277,283,293,294,298,312,335,355,356,26,415,59,142,246,258],[263,264,19,280,292,297,328,341,358,363,368,56,58,97,132,156],[234,236,237,248,265,270,278,285,286,287,289,300,321,327,337,344],[369,370,414,426,450,168,182,247,249,250,267,271,279,295,303,306],[307,311,313,326,345,346,357,379,385,388,390,413,429,437,86,251],[252,260,266,269,275,296,301,302,310,318,319,320,331,333,338,343],[347,352,361,362,373,376,384,27,424,425,427,428,436,32,452,49],[94,550,789,159,162,245,259,473,272,282,288]]
def s27_d_2 : List (List Nat) := [[w330,w11,w5],[w331,w24,w5],[w418,w20,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 3 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w6,w3,w332,w11],[w6,w212,w11,w5],[w330,w0,w2,w5],[w8,w212,w27,w5],[w6,w213,w11,w5],[w8,w213,w27,w5],[w6,w3,w120,w11],[w6,w3,w180,w20],[w18,w8,w37,w20],[w6,w8,w120,w11],[w92,w8,w1,w20],[w8,w419,w1,w20],[w6,w8,w180,w20],[w38,w62,w2,w5],[w30,w18,w121,w5],[w181,w18,w0,w5],[w30,w18,w20,w5],[w38,w24,w11,w5],[w6,w120,w11,w5],[w331,w0,w1,w5],[w38,w420,w1,w5],[w38,w72,w2,w5],[w38,w1,w20,w5],[w6,w180,w20,w5],[w182,w9,w11,w5],[w74,w8,w9,w27],[w8,w120,w27,w5],[w8,w180,w27,w5],[w40,w333,w0,w2],[w421,w1,w9,w5],[w12,w161,w0,w13],[w34,w9,w81,w5],[w34,w9,w20,w5],[w145,w11,w7,w5],[w10,w145,w11,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 3) (nx := s27_x_2) (decHints s27_P 7 [4568051003524442671,41714]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 35 = s27_d_3.length := rfl
def s27_d_4_0 : List (List Nat) := [[w6,w3,w334,w1,w11],[w6,w3,w0,w332,w2],[w6,w214,w1,w11,w5],[w6,w0,w212,w2,w5],[w8,w214,w1,w27,w5],[w66,w3,w58,w1,w11],[w66,w3,w4,w32,w11],[w38,w3,w0,w2,w26],[w38,w0,w19,w2,w5],[w8,w19,w9,w20,w5],[w34,w0,w9,w2,w5],[w17,w23,w0,w2,w5],[w17,w3,w0,w9,w27],[w15,w93,w0,w2,w5],[w93,w0,w2,w335,w5],[w17,w3,w9,w20,w5],[w34,w23,w3,w0,w2],[w10,w15,w183,w0,w2],[w17,w48,w122,w0,w2],[w6,w215,w1,w11,w5],[w6,w0,w213,w2,w5],[w8,w215,w1,w27,w5],[w38,w0,w43,w2,w5],[w8,w43,w9,w20,w5],[w6,w4,w1,w20,w5],[w30,w18,w0,w2,w5],[w38,w0,w1,w2,w5],[w6,w3,w37,w1,w20],[w6,w30,w3,w1,w20],[w6,w3,w4,w16,w20],[w6,w18,w3,w4,w20],[w82,w38,w0,w2,w5],[w6,w3,w123,w1,w11],[w6,w3,w0,w120,w2],[w38,w3,w0,w2,w13],[w6,w3,w72,w9,w2],[w6,w3,w1,w9,w20],[w29,w6,w3,w1,w20],[w6,w3,w4,w1,w216],[w6,w3,w4,w1,w81],[w6,w4,w1,w336,w20],[w6,w3,w184,w1,w20],[w217,w6,w3,w1,w20],[w6,w3,w121,w4,w1],[w6,w30,w3,w121,w1],[w6,w181,w3,w0,w1],[w38,w3,w0,w16,w2],[w92,w3,w0,w16,w2],[w6,w3,w62,w9,w2],[w6,w3,w62,w94,w2],[w6,w3,w4,w124,w11],[w6,w3,w24,w9,w11],[w47,w8,w9,w11,w5],[w39,w422,w0,w2,w5],[w12,w34,w3,w0,w9],[w12,w8,w0,w37,w16],[w18,w8,w0,w37,w28],[w6,w8,w37,w1,w20],[w8,w37,w1,w20,w5],[w12,w30,w8,w0,w16],[w6,w30,w8,w1,w20],[w6,w8,w4,w16,w20],[w12,w8,w0,w16,w9],[w12,w29,w8,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_0 : LevelN true s27_T 4 s27_d_4_0 := levelStep_fast (nl := 35) (nx := s27_x_3) (decHints s27_P 15 [17748444197295421999,9180573955368640343,2603179532318711]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_1 : List (List Nat) := [[w8,w72,w4,w16,w2],[w8,w0,w4,w16,w185],[w34,w0,w95,w2,w5],[w8,w4,w16,w11,w56],[w186,w8,w0,w4,w16],[w8,w0,w96,w4,w16],[w187,w8,w0,w4,w16],[w12,w8,w0,w16,w95],[w12,w83,w8,w0,w16],[w8,w4,w16,w20,w5],[w8,w0,w105,w4,w16],[w6,w18,w8,w4,w20],[w146,w0,w162,w2,w5],[w146,w38,w0,w2,w5],[w6,w8,w123,w1,w11],[w6,w8,w0,w120,w2],[w38,w8,w0,w2,w13],[w6,w8,w72,w9,w2],[w6,w8,w1,w9,w20],[w92,w8,w0,w1,w28],[w29,w6,w8,w1,w20],[w6,w8,w4,w1,w216],[w6,w8,w4,w1,w81],[w6,w4,w1,w218,w20],[w6,w8,w184,w1,w20],[w217,w6,w8,w1,w20],[w8,w84,w37,w1,w11],[w8,w84,w4,w16,w11],[w6,w8,w121,w4,w1],[w6,w30,w8,w121,w1],[w6,w181,w8,w0,w1],[w8,w62,w4,w16,w2],[w8,w0,w4,w16,w106],[w38,w8,w0,w16,w2],[w92,w8,w0,w16,w2],[w6,w8,w62,w9,w2],[w6,w8,w62,w94,w2],[w8,w337,w4,w1,w11],[w6,w8,w4,w124,w11],[w6,w8,w24,w9,w11],[w6,w37,w1,w20,w5],[w6,w121,w4,w1,w5],[w83,w18,w0,w2,w5],[w18,w38,w0,w2,w5],[w30,w18,w0,w125,w5],[w126,w30,w18,w0,w5],[w30,w18,w62,w2,w5],[w127,w30,w18,w2,w5],[w30,w18,w0,w106,w5],[w128,w30,w18,w0,w5],[w30,w18,w0,w11,w5],[w21,w30,w18,w0,w5],[w30,w18,w0,w28,w5],[w12,w30,w18,w0,w5],[w6,w30,w121,w1,w5],[w6,w181,w0,w1,w5],[w6,w30,w1,w20,w5],[w38,w0,w16,w2,w5],[w92,w0,w16,w2,w5],[w6,w4,w16,w20,w5],[w6,w62,w9,w2,w5],[w6,w62,w94,w2,w5],[w6,w18,w4,w20,w5],[w6,w4,w124,w11,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_1 : LevelN true s27_T 4 s27_d_4_1 := levelStep_fast (nl := 35) (nx := s27_x_3) (decHints s27_P 19 [18383469323790383423,4588317270047477745,14480040015688578810,53949495871]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_2 : List (List Nat) := [[w6,w24,w9,w11,w5],[w38,w0,w24,w2,w5],[w76,w38,w0,w2,w5],[w129,w163,w0,w1,w5],[w6,w123,w1,w11,w5],[w38,w0,w1,w11,w5],[w21,w38,w0,w1,w5],[w6,w0,w120,w2,w5],[w29,w38,w0,w2,w5],[w83,w38,w0,w2,w5],[w38,w0,w1,w423,w5],[w424,w38,w0,w1,w5],[w38,w0,w2,w5,w13],[w73,w38,w0,w2,w5],[w38,w0,w1,w28,w5],[w12,w38,w0,w1,w5],[w6,w72,w9,w2,w5],[w6,w1,w9,w20,w5],[w29,w6,w1,w20,w5],[w6,w4,w1,w216,w5],[w6,w4,w1,w81,w5],[w163,w4,w1,w20,w5],[w425,w4,w1,w20,w5],[w6,w184,w1,w20,w5],[w217,w6,w1,w20,w5],[w107,w8,w9,w11,w5],[w74,w8,w9,w11,w5],[w8,w24,w9,w27,w5],[w182,w4,w1,w11,w5],[w74,w8,w4,w1,w27],[w182,w0,w9,w2,w5],[w66,w4,w1,w27,w5],[w8,w123,w1,w27,w5],[w34,w0,w9,w11,w5],[w8,w4,w124,w27,w5],[w8,w4,w1,w426,w5],[w427,w4,w1,w27,w5],[w8,w184,w1,w27,w5],[w428,w4,w1,w27,w5],[w39,w0,w147,w2,w5],[w39,w4,w1,w20,w5],[w40,w338,w0,w1,w2],[w333,w0,w9,w2,w5],[w40,w77,w0,w2,w13],[w12,w77,w0,w9,w13],[w429,w0,w9,w2,w5],[w77,w72,w9,w2,w5],[w77,w1,w9,w20,w5],[w39,w430,w0,w2,w5],[w431,w0,w9,w2,w5],[w39,w0,w51,w2,w13],[w12,w39,w0,w9,w13],[w432,w0,w9,w2,w5],[w39,w72,w9,w2,w5],[w39,w0,w433,w2,w5],[w39,w1,w9,w20,w5],[w8,w0,w96,w9,w13],[w21,w34,w0,w9,w5],[w12,w34,w8,w0,w9],[w161,w0,w2,w5,w13],[w12,w34,w0,w9,w13],[w34,w0,w9,w85,w5],[w78,w34,w0,w9,w5],[w34,w161,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_2 : LevelN true s27_T 4 s27_d_4_2 := levelStep_fast (nl := 35) (nx := s27_x_3) (decHints s27_P 28 [17906286819180804223,12660733110694809379,1364924264255304693,17451275873663776303,4599290879125737286,58365]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_3 : List (List Nat) := [[w161,w0,w9,w2,w5],[w34,w0,w9,w28,w5],[w12,w34,w0,w9,w5],[w8,w9,w20,w5,w13],[w8,w9,w81,w5,w13],[w79,w0,w147,w2,w5],[w79,w4,w1,w20,w5],[w34,w4,w1,w81,w5],[w34,w0,w162,w2,w5],[w161,w0,w1,w2,w5],[w34,w0,w188,w2,w5],[w34,w4,w1,w20,w5],[w23,w0,w2,w335,w5],[w23,w24,w11,w7,w5],[w12,w23,w0,w7,w13],[w23,w72,w2,w7,w5],[w23,w1,w20,w7,w5],[w3,w9,w11,w189,w5],[w145,w0,w2,w7,w5],[w47,w3,w9,w27,w7],[w74,w3,w9,w27,w7],[w339,w3,w9,w27,w7],[w340,w3,w0,w9,w27],[w15,w434,w0,w2,w5],[w15,w12,w22,w0,w13],[w15,w435,w0,w2,w5],[w15,w22,w72,w2,w5],[w15,w22,w1,w20,w5],[w436,w0,w9,w2,w5],[w12,w49,w0,w9,w13],[w437,w0,w9,w2,w5],[w49,w72,w9,w2,w5],[w49,w1,w9,w20,w5],[w12,w93,w0,w7,w13],[w17,w93,w0,w2,w5],[w17,w3,w9,w81,w5],[w38,w3,w0,w32,w2],[w10,w23,w24,w11,w7],[w47,w23,w3,w11,w7],[w47,w3,w59,w11,w7],[w10,w75,w9,w11,w7],[w10,w145,w0,w2,w7],[w145,w3,w75,w11,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_3 : LevelN true s27_T 4 s27_d_4_3 := levelStep_fast (nl := 35) (nx := s27_x_3) (decHints s27_P 13 [17685604942831089007,9167986419060600724,38905]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4 : List (List Nat) := ((s27_d_4_0 ++ s27_d_4_1) ++ (s27_d_4_2 ++ s27_d_4_3))
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := (LevelN_append (LevelN_append s27_l_4_0 s27_l_4_1) (LevelN_append s27_l_4_2 s27_l_4_3))
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 235 = s27_d_4.length := by decide +kernel
def s27_d_5_0 : List (List Nat) := [[w6,w3,w4,w1,w11,w60],[w6,w3,w0,w334,w1,w2],[w97,w6,w0,w1,w2,w7],[w67,w8,w4,w1,w11,w5],[w6,w53,w4,w1,w11,w5],[w6,w0,w214,w1,w2,w5],[w97,w6,w0,w1,w2,w5],[w8,w53,w4,w1,w27,w5],[w10,w86,w4,w1,w11,w5],[w67,w3,w4,w1,w27,w7],[w67,w3,w4,w1,w27,w5],[w10,w3,w4,w32,w11,w60],[w66,w3,w0,w58,w1,w2],[w10,w86,w50,w1,w11,w7],[w66,w3,w0,w4,w32,w2],[w10,w86,w4,w25,w11,w7],[w67,w3,w4,w32,w11,w7],[w10,w66,w4,w1,w11,w7],[w79,w87,w3,w0,w1,w2],[w6,w3,w0,w9,w2,w26],[w17,w8,w0,w9,w2,w5],[w6,w0,w19,w9,w2,w5],[w8,w0,w19,w9,w11,w5],[w21,w8,w0,w19,w9,w5],[w39,w0,w19,w9,w2,w5],[w8,w0,w19,w9,w28,w5],[w12,w8,w0,w19,w9,w5],[w12,w41,w8,w0,w4,w19],[w8,w4,w1,w19,w20,w5],[w34,w3,w0,w9,w2,w7],[w34,w0,w4,w1,w2,w5],[w10,w46,w0,w9,w2,w5],[w23,w0,w19,w2,w7,w5],[w17,w3,w0,w9,w11,w5],[w3,w0,w19,w9,w27,w7],[w63,w0,w4,w1,w27,w7],[w17,w3,w0,w4,w1,w27],[w17,w22,w0,w9,w2,w5],[w15,w22,w0,w19,w2,w5],[w40,w22,w0,w19,w2,w7],[w49,w0,w9,w2,w5,w26],[w15,w22,w0,w2,w5,w26],[w17,w48,w0,w9,w2,w5],[w15,w3,w0,w51,w2,w26],[w17,w21,w3,w0,w9,w5],[w93,w0,w2,w7,w5,w26],[w17,w3,w0,w52,w2,w5],[w17,w3,w0,w98,w2,w5],[w17,w3,w0,w9,w28,w5],[w17,w12,w3,w0,w9,w5],[w148,w3,w0,w9,w2,w5],[w3,w19,w9,w20,w7,w5],[w12,w341,w3,w0,w4,w1],[w63,w4,w1,w20,w7,w5],[w17,w3,w0,w149,w2,w5],[w17,w3,w4,w1,w20,w5],[w10,w23,w0,w19,w2,w7],[w10,w23,w3,w0,w2,w26],[w23,w3,w0,w11,w7,w26],[w15,w23,w3,w0,w2,w26],[w23,w3,w0,w2,w7,w13],[w21,w23,w3,w0,w7,w26],[w10,w46,w0,w52,w2,w7],[w10,w46,w0,w149,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 52 [4549756877732510255,2159052772754806770,17857299794686869373,2059269517911821597,17361129396698824491,13453482453223071005,16140089556268434933,6573908499442888929,17820687596453125212,859952]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w17,w23,w3,w0,w2,w7],[w10,w93,w0,w2,w7,w26],[w34,w64,w3,w0,w4,w2],[w10,w34,w0,w9,w2,w7],[w17,w34,w3,w0,w9,w2],[w10,w46,w0,w130,w2,w7],[w10,w46,w0,w219,w2,w7],[w10,w46,w0,w9,w11,w7],[w10,w21,w46,w0,w9,w7],[w10,w46,w0,w59,w2,w7],[w10,w46,w93,w0,w2,w7],[w23,w3,w0,w19,w11,w7],[w22,w23,w0,w19,w2,w7],[w15,w3,w0,w59,w2,w26],[w40,w23,w0,w19,w2,w7],[w21,w23,w3,w0,w19,w7],[w10,w183,w0,w9,w2,w7],[w10,w15,w22,w0,w2,w26],[w10,w48,w0,w68,w2,w26],[w17,w3,w0,w98,w11,w7],[w17,w3,w0,w9,w2,w88],[w17,w122,w3,w0,w9,w2],[w15,w108,w3,w0,w2,w26],[w22,w0,w19,w2,w7,w109],[w17,w48,w22,w0,w2,w7],[w17,w22,w0,w9,w2,w88],[w15,w22,w0,w19,w2,w88],[w15,w122,w22,w0,w19,w2],[w17,w122,w22,w0,w9,w2],[w17,w15,w22,w0,w2,w7],[w15,w183,w3,w0,w2,w7],[w15,w22,w55,w0,w2,w26],[w40,w49,w0,w9,w2,w26],[w15,w22,w49,w0,w2,w26],[w15,w183,w22,w3,w0,w2],[w17,w48,w0,w68,w2,w7],[w17,w48,w0,w98,w2,w7],[w148,w3,w0,w98,w2,w7],[w17,w21,w3,w0,w98,w7],[w15,w148,w3,w0,w2,w7],[w10,w8,w24,w9,w11,w7],[w6,w131,w4,w1,w11,w5],[w6,w0,w215,w1,w2,w5],[w220,w6,w0,w1,w2,w5],[w6,w0,w438,w4,w1,w2],[w8,w131,w4,w1,w27,w5],[w6,w0,w4,w439,w1,w2],[w6,w0,w43,w9,w2,w5],[w6,w0,w4,w1,w440,w2],[w8,w0,w43,w9,w11,w5],[w21,w8,w0,w43,w9,w5],[w39,w0,w43,w9,w2,w5],[w8,w0,w43,w9,w28,w5],[w12,w8,w0,w43,w9,w5],[w12,w41,w8,w0,w4,w43],[w12,w164,w8,w0,w4,w1],[w8,w4,w1,w43,w20,w5],[w12,w3,w0,w4,w16,w7],[w6,w0,w4,w1,w28,w5],[w6,w3,w4,w1,w20,w7],[w12,w6,w0,w4,w1,w5],[w6,w0,w37,w1,w2,w5],[w30,w18,w3,w0,w2,w7],[w6,w30,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 53 [3323092609452079183,9152155705879155167,16275765893483982888,2918065991405072932,12675661044538634720,14119543268268792564,1108720517687767005,1366332261799278793,303]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w6,w0,w4,w16,w2,w5],[w6,w18,w0,w4,w2,w5],[w6,w3,w0,w4,w1,w342],[w6,w3,w0,w4,w1,w441],[w165,w6,w3,w4,w1,w11],[w6,w3,w0,w343,w1,w2],[w6,w344,w0,w1,w2,w7],[w82,w6,w3,w0,w9,w2],[w6,w0,w4,w1,w11,w5],[w21,w6,w0,w4,w1,w5],[w6,w0,w1,w9,w2,w5],[w29,w6,w0,w1,w2,w5],[w38,w3,w0,w1,w2,w7],[w6,w3,w0,w37,w1,w28],[w12,w6,w3,w0,w37,w1],[w30,w18,w3,w0,w2,w5],[w6,w30,w3,w0,w1,w28],[w12,w6,w30,w3,w0,w1],[w6,w3,w0,w4,w16,w28],[w12,w6,w3,w0,w4,w16],[w6,w18,w3,w0,w4,w28],[w12,w6,w18,w3,w0,w4],[w6,w0,w4,w1,w342,w5],[w6,w442,w0,w4,w1,w5],[w165,w6,w4,w1,w11,w5],[w6,w0,w343,w1,w2,w5],[w6,w344,w0,w1,w2,w5],[w82,w6,w0,w9,w2,w5],[w6,w3,w4,w1,w11,w56],[w132,w6,w3,w4,w1,w11],[w6,w3,w0,w4,w1,w27],[w186,w6,w3,w0,w4,w1],[w221,w6,w3,w0,w4,w1],[w6,w3,w0,w96,w4,w1],[w6,w3,w0,w4,w1,w222],[w223,w6,w3,w0,w4,w1],[w6,w3,w0,w123,w1,w2],[w133,w6,w3,w0,w1,w2],[w6,w3,w0,w4,w1,w224],[w187,w6,w3,w0,w4,w1],[w6,w3,w0,w4,w1,w225],[w6,w3,w0,w4,w1,w226],[w38,w3,w0,w1,w2,w5],[w6,w3,w0,w9,w2,w13],[w73,w6,w3,w0,w9,w2],[w6,w3,w0,w1,w9,w28],[w12,w6,w3,w0,w1,w9],[w29,w6,w3,w0,w1,w28],[w12,w29,w6,w3,w0,w1],[w6,w3,w0,w4,w147,w2],[w227,w6,w3,w0,w4,w2],[w6,w3,w228,w4,w1,w2],[w134,w6,w3,w4,w1,w2],[w6,w3,w0,w4,w1,w229],[w230,w6,w3,w0,w4,w1],[w6,w3,w0,w4,w1,w231],[w6,w3,w0,w4,w1,w232],[w6,w3,w0,w1,w188,w2],[w233,w6,w3,w0,w1,w2],[w6,w3,w0,w4,w1,w85],[w78,w6,w3,w0,w4,w1],[w6,w3,w72,w4,w1,w2],[w6,w3,w234,w4,w1,w2],[w6,w3,w0,w235,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 29 [17820500719730618671,17065255470945259334,8002601823353700127,17433961459263432437,12634285321366372247,128952312]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w6,w3,w0,w236,w1,w2],[w6,w3,w0,w4,w1,w185],[w6,w3,w0,w4,w1,w237],[w6,w3,w4,w1,w2,w20],[w150,w6,w3,w4,w1,w2],[w6,w3,w4,w1,w20,w5],[w6,w0,w4,w1,w28,w336],[w6,w3,w0,w4,w1,w20],[w6,w3,w4,w1,w28,w20],[w6,w3,w4,w1,w20],[w150,w6,w3,w4,w1,w28],[w12,w6,w443,w0,w4,w1],[w6,w3,w0,w105,w4,w1],[w6,w3,w0,w238,w1,w2],[w6,w3,w239,w0,w1,w2],[w6,w3,w0,w4,w240,w2],[w6,w3,w241,w0,w4,w2],[w6,w3,w0,w4,w1,w242],[w6,w3,w243,w0,w4,w1],[w6,w3,w84,w4,w1,w11],[w6,w3,w0,w244,w1,w2],[w6,w3,w0,w245,w1,w2],[w6,w3,w0,w4,w246,w2],[w6,w3,w0,w247,w4,w2],[w6,w3,w0,w4,w1,w248],[w6,w249,w3,w0,w4,w1],[w6,w151,w3,w4,w1,w11],[w6,w3,w0,w4,w250,w2],[w6,w3,w251,w0,w4,w2],[w30,w3,w0,w37,w1,w2],[w6,w3,w0,w37,w16,w2],[w6,w18,w3,w0,w37,w2],[w6,w3,w0,w37,w1,w11],[w21,w6,w3,w0,w37,w1],[w6,w3,w0,w1,w95,w2],[w190,w6,w3,w0,w1,w2],[w6,w3,w0,w4,w252,w2],[w6,w3,w0,w4,w253,w2],[w6,w3,w0,w4,w1,w125],[w6,w126,w3,w0,w4,w1],[w6,w30,w3,w0,w16,w2],[w6,w30,w18,w3,w0,w2],[w6,w3,w0,w1,w162,w2],[w83,w6,w3,w0,w1,w2],[w6,w30,w3,w0,w1,w125],[w6,w126,w30,w3,w0,w1],[w6,w30,w3,w0,w1,w11],[w21,w6,w30,w3,w0,w1],[w6,w3,w0,w254,w1,w2],[w6,w255,w3,w0,w1,w2],[w18,w3,w0,w4,w16,w2],[w6,w3,w0,w16,w9,w2],[w29,w6,w3,w0,w16,w2],[w6,w3,w0,w4,w16,w11],[w21,w6,w3,w0,w4,w16],[w6,w3,w0,w16,w95,w2],[w83,w6,w3,w0,w16,w2],[w6,w3,w0,w256,w1,w2],[w6,w3,w0,w257,w1,w2],[w6,w3,w62,w4,w1,w2],[w127,w6,w3,w4,w1,w2],[w6,w3,w0,w94,w1,w2],[w152,w6,w3,w0,w1,w2],[w6,w3,w0,w4,w1,w106]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 23 [8067062039441350492,6196829752824675572,2386344023911431631,9180011773067718959,111593612795]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w6,w128,w3,w0,w4,w1],[w6,w18,w3,w0,w9,w2],[w29,w6,w18,w3,w0,w2],[w6,w18,w3,w62,w4,w2],[w127,w6,w18,w3,w4,w2],[w6,w18,w3,w0,w94,w2],[w152,w6,w18,w3,w0,w2],[w6,w18,w3,w0,w4,w106],[w6,w128,w18,w3,w0,w4],[w6,w18,w3,w0,w4,w11],[w21,w6,w18,w3,w0,w4],[w6,w3,w258,w4,w1,w2],[w6,w259,w3,w4,w1,w2],[w6,w3,w0,w260,w1,w2],[w6,w261,w3,w0,w1,w2],[w6,w3,w0,w4,w262,w2],[w6,w263,w3,w0,w4,w2],[w6,w3,w0,w264,w1,w2],[w6,w3,w0,w265,w1,w2],[w6,w3,w0,w4,w266,w2],[w6,w3,w0,w4,w267,w2],[w6,w3,w0,w4,w124,w2],[w268,w6,w3,w0,w4,w2],[w6,w3,w0,w4,w1,w269],[w270,w6,w3,w0,w4,w1],[w6,w3,w69,w4,w1,w11],[w6,w3,w0,w4,w1,w271],[w6,w3,w0,w4,w272,w1],[w104,w6,w3,w4,w1,w11],[w6,w3,w0,w175,w1,w2],[w273,w6,w3,w0,w1,w2],[w6,w3,w0,w4,w1,w274],[w275,w6,w3,w0,w4,w1],[w6,w3,w4,w1,w24,w11],[w6,w3,w0,w24,w9,w2],[w6,w3,w0,w4,w1,w276],[w6,w3,w0,w4,w1,w277],[w65,w6,w3,w4,w1,w11],[w6,w3,w0,w278,w1,w2],[w6,w3,w279,w0,w1,w2],[w76,w6,w3,w0,w9,w2],[w21,w6,w3,w4,w1,w11],[w6,w3,w0,w153,w1,w2],[w129,w6,w3,w0,w1,w2],[w6,w3,w0,w1,w9,w11],[w29,w6,w3,w0,w1,w11],[w6,w3,w0,w153,w1,w11],[w129,w6,w3,w0,w1,w11],[w21,w6,w3,w0,w1,w9],[w29,w21,w6,w3,w0,w1],[w29,w6,w3,w0,w9,w2],[w6,w38,w3,w0,w1,w2],[w6,w92,w3,w0,w1,w2],[w6,w3,w280,w4,w1,w2],[w6,w3,w281,w4,w1,w2],[w6,w3,w4,w1,w118,w2],[w282,w6,w3,w4,w1,w2],[w6,w3,w0,w1,w177,w2],[w283,w6,w3,w0,w1,w2],[w6,w3,w0,w71,w1,w2],[w6,w3,w0,w284,w1,w2],[w47,w8,w4,w1,w11,w5],[w47,w8,w0,w9,w2,w5],[w8,w3,w24,w9,w11,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 15 [16109690294941184415,9180009699392420113,206915911970420219,6]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_5 : List (List Nat) := [[w66,w3,w4,w1,w11,w5],[w165,w8,w4,w1,w27,w5],[w82,w39,w0,w9,w2,w5],[w34,w3,w0,w9,w2,w5],[w12,w8,w3,w0,w9,w13],[w8,w3,w1,w9,w20,w5],[w12,w34,w3,w0,w4,w1],[w8,w0,w37,w16,w2,w5],[w18,w8,w0,w37,w2,w5],[w6,w8,w0,w37,w1,w28],[w12,w6,w8,w0,w37,w1],[w190,w8,w0,w1,w2,w5],[w8,w0,w37,w1,w28,w5],[w12,w8,w0,w37,w1,w5],[w30,w8,w0,w16,w2,w5],[w30,w18,w8,w0,w2,w5],[w6,w30,w8,w0,w1,w28],[w12,w6,w30,w8,w0,w1],[w6,w8,w0,w4,w16,w28],[w12,w6,w8,w0,w4,w16],[w8,w0,w16,w9,w2,w5],[w29,w8,w0,w16,w2,w5],[w73,w8,w0,w4,w16,w2],[w12,w8,w0,w4,w1,w16],[w34,w0,w4,w16,w2,w5],[w8,w0,w4,w16,w11,w5],[w21,w8,w0,w4,w16,w5],[w8,w0,w4,w16,w2,w56],[w110,w8,w0,w4,w16,w2],[w8,w0,w16,w95,w2,w5],[w83,w8,w0,w16,w2,w5],[w8,w0,w4,w16,w28,w5],[w8,w0,w4,w16,w2,w191],[w12,w8,w0,w4,w16,w2],[w12,w8,w0,w4,w16,w5],[w12,w8,w0,w4,w16],[w6,w18,w8,w0,w4,w28],[w12,w6,w18,w8,w0,w4],[w6,w0,w4,w1,w444,w5],[w6,w445,w0,w4,w1,w5],[w6,w446,w0,w4,w1,w2],[w285,w6,w4,w1,w11,w5],[w6,w447,w0,w4,w1,w2],[w345,w18,w0,w4,w2,w5],[w6,w0,w448,w1,w2,w5],[w6,w449,w0,w1,w2,w5],[w6,w450,w0,w4,w1,w2],[w146,w30,w0,w1,w2,w5],[w146,w6,w0,w9,w2,w5],[w6,w0,w4,w1,w2,w218],[w6,w346,w0,w4,w1,w2],[w6,w8,w4,w1,w11,w56],[w132,w6,w8,w4,w1,w11],[w6,w8,w0,w4,w1,w27],[w186,w6,w8,w0,w4,w1],[w221,w6,w8,w0,w4,w1],[w6,w8,w0,w96,w4,w1],[w6,w8,w0,w4,w1,w222],[w223,w6,w8,w0,w4,w1],[w6,w8,w0,w123,w1,w2],[w133,w6,w8,w0,w1,w2],[w6,w8,w0,w4,w1,w224],[w187,w6,w8,w0,w4,w1],[w6,w8,w0,w4,w1,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_5 : LevelN true s27_T 5 s27_d_5_5 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 65 [17941355512356593500,9216613887694193471,13040823597533232382,18383593612623936079,6883183235736100741,11957214880687171321,17554973049476152239,17379918139049837341,8019220433897041812,1099755715588390599,4547777958166636029,2160899927524218111,12850340671315]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_6 : List (List Nat) := [[w6,w8,w0,w4,w1,w226],[w38,w8,w0,w1,w2,w5],[w6,w8,w0,w9,w2,w13],[w73,w6,w8,w0,w9,w2],[w6,w8,w0,w1,w9,w28],[w12,w6,w8,w0,w1,w9],[w92,w8,w0,w1,w2,w5],[w29,w6,w8,w0,w1,w28],[w12,w29,w6,w8,w0,w1],[w6,w8,w0,w4,w147,w2],[w227,w6,w8,w0,w4,w2],[w6,w8,w228,w4,w1,w2],[w134,w6,w8,w4,w1,w2],[w6,w8,w0,w4,w1,w229],[w230,w6,w8,w0,w4,w1],[w6,w8,w0,w4,w1,w231],[w6,w8,w0,w4,w1,w232],[w6,w8,w0,w1,w188,w2],[w233,w6,w8,w0,w1,w2],[w6,w8,w0,w4,w1,w85],[w78,w6,w8,w0,w4,w1],[w6,w8,w72,w4,w1,w2],[w6,w8,w234,w4,w1,w2],[w6,w8,w0,w235,w1,w2],[w6,w8,w0,w236,w1,w2],[w6,w8,w0,w4,w1,w185],[w6,w8,w0,w4,w1,w237],[w6,w8,w4,w1,w2,w20],[w150,w6,w8,w4,w1,w2],[w6,w8,w4,w1,w20,w5],[w6,w0,w4,w1,w28,w218],[w6,w8,w0,w4,w1,w20],[w6,w8,w4,w1,w28,w20],[w6,w8,w4,w1,w20],[w150,w6,w8,w4,w1,w28],[w12,w6,w346,w0,w4,w1],[w6,w8,w0,w105,w4,w1],[w6,w8,w0,w238,w1,w2],[w6,w8,w239,w0,w1,w2],[w6,w8,w0,w4,w240,w2],[w6,w8,w241,w0,w4,w2],[w6,w8,w0,w4,w1,w242],[w6,w8,w243,w0,w4,w1],[w8,w0,w84,w37,w1,w2],[w8,w0,w84,w4,w16,w2],[w6,w8,w84,w4,w1,w11],[w6,w8,w0,w244,w1,w2],[w6,w8,w0,w245,w1,w2],[w6,w8,w0,w4,w246,w2],[w6,w8,w0,w247,w4,w2],[w166,w8,w0,w37,w1,w2],[w166,w8,w0,w4,w16,w2],[w6,w8,w0,w4,w1,w248],[w6,w249,w8,w0,w4,w1],[w6,w151,w8,w4,w1,w11],[w6,w8,w0,w4,w250,w2],[w6,w8,w251,w0,w4,w2],[w30,w8,w0,w37,w1,w2],[w6,w8,w0,w37,w16,w2],[w6,w18,w8,w0,w37,w2],[w6,w8,w0,w37,w1,w11],[w21,w6,w8,w0,w37,w1],[w6,w8,w0,w1,w95,w2],[w190,w6,w8,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_6 : LevelN true s27_T 5 s27_d_5_6 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 40 [6875297470044044095,2160689628630186491,18244609594569088947,16091923867366022953,3452836015489794097,17626973472674346438,17577760430304124793,1797571627726221791,418529759]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_7 : List (List Nat) := [[w6,w8,w0,w4,w252,w2],[w6,w8,w0,w4,w253,w2],[w6,w8,w0,w4,w1,w125],[w6,w126,w8,w0,w4,w1],[w6,w30,w8,w0,w16,w2],[w6,w30,w18,w8,w0,w2],[w6,w8,w0,w1,w162,w2],[w83,w6,w8,w0,w1,w2],[w6,w30,w8,w0,w1,w125],[w6,w126,w30,w8,w0,w1],[w6,w30,w8,w0,w1,w11],[w21,w6,w30,w8,w0,w1],[w6,w8,w0,w254,w1,w2],[w6,w255,w8,w0,w1,w2],[w18,w8,w0,w4,w16,w2],[w6,w8,w0,w16,w9,w2],[w29,w6,w8,w0,w16,w2],[w8,w0,w4,w16,w2,w192],[w193,w8,w0,w4,w16,w2],[w6,w8,w0,w4,w16,w11],[w21,w6,w8,w0,w4,w16],[w6,w8,w0,w16,w95,w2],[w83,w6,w8,w0,w16,w2],[w6,w8,w0,w256,w1,w2],[w6,w8,w0,w257,w1,w2],[w6,w8,w62,w4,w1,w2],[w127,w6,w8,w4,w1,w2],[w6,w8,w0,w94,w1,w2],[w152,w6,w8,w0,w1,w2],[w6,w8,w0,w4,w1,w106],[w6,w128,w8,w0,w4,w1],[w6,w18,w8,w0,w9,w2],[w29,w6,w18,w8,w0,w2],[w6,w18,w8,w62,w4,w2],[w127,w6,w18,w8,w4,w2],[w6,w18,w8,w0,w94,w2],[w152,w6,w18,w8,w0,w2],[w6,w18,w8,w0,w4,w106],[w6,w128,w18,w8,w0,w4],[w6,w18,w8,w0,w4,w11],[w21,w6,w18,w8,w0,w4],[w6,w8,w258,w4,w1,w2],[w6,w259,w8,w4,w1,w2],[w6,w8,w0,w260,w1,w2],[w6,w261,w8,w0,w1,w2],[w6,w8,w0,w4,w262,w2],[w6,w263,w8,w0,w4,w2],[w6,w8,w0,w264,w1,w2],[w6,w8,w0,w265,w1,w2],[w6,w8,w0,w4,w266,w2],[w6,w8,w0,w4,w267,w2],[w8,w0,w337,w4,w1,w2],[w451,w8,w0,w4,w1,w2],[w6,w8,w0,w4,w124,w2],[w268,w6,w8,w0,w4,w2],[w6,w8,w0,w4,w1,w269],[w270,w6,w8,w0,w4,w1],[w6,w8,w69,w4,w1,w11],[w6,w8,w0,w4,w1,w271],[w6,w8,w0,w4,w272,w1],[w104,w6,w8,w4,w1,w11],[w8,w0,w452,w4,w1,w2],[w453,w8,w0,w4,w1,w2],[w6,w8,w0,w175,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_7 : LevelN true s27_T 5 s27_d_5_7 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 23 [2158422547768754655,10672963146785267540,9942050081499922911,9942331554094793183,13818202484299788735,11807235570]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_8 : List (List Nat) := [[w273,w6,w8,w0,w1,w2],[w6,w8,w0,w4,w1,w274],[w275,w6,w8,w0,w4,w1],[w6,w8,w4,w1,w24,w11],[w6,w8,w0,w24,w9,w2],[w6,w8,w0,w4,w1,w276],[w6,w8,w0,w4,w1,w277],[w65,w6,w8,w4,w1,w11],[w6,w8,w0,w278,w1,w2],[w6,w8,w279,w0,w1,w2],[w76,w6,w8,w0,w9,w2],[w21,w6,w8,w4,w1,w11],[w6,w8,w0,w153,w1,w2],[w129,w6,w8,w0,w1,w2],[w6,w8,w0,w1,w9,w11],[w29,w6,w8,w0,w1,w11],[w6,w8,w0,w153,w1,w11],[w129,w6,w8,w0,w1,w11],[w21,w6,w8,w0,w1,w9],[w29,w21,w6,w8,w0,w1],[w29,w6,w8,w0,w9,w2],[w6,w38,w8,w0,w1,w2],[w6,w92,w8,w0,w1,w2],[w6,w8,w280,w4,w1,w2],[w6,w8,w281,w4,w1,w2],[w8,w0,w4,w1,w454,w2],[w455,w8,w0,w4,w1,w2],[w6,w8,w4,w1,w118,w2],[w282,w6,w8,w4,w1,w2],[w6,w8,w0,w1,w177,w2],[w283,w6,w8,w0,w1,w2],[w6,w8,w0,w71,w1,w2],[w6,w8,w0,w284,w1,w2],[w6,w0,w238,w1,w2,w5],[w6,w239,w0,w1,w2,w5],[w6,w0,w4,w240,w2,w5],[w6,w241,w0,w4,w2,w5],[w6,w0,w4,w1,w242,w5],[w6,w243,w0,w4,w1,w5],[w6,w84,w4,w1,w11,w5],[w6,w0,w244,w1,w2,w5],[w6,w0,w245,w1,w2,w5],[w6,w0,w4,w246,w2,w5],[w6,w0,w247,w4,w2,w5],[w6,w0,w4,w1,w248,w5],[w6,w249,w0,w4,w1,w5],[w6,w151,w4,w1,w11,w5],[w6,w0,w4,w250,w2,w5],[w6,w251,w0,w4,w2,w5],[w194,w18,w0,w4,w2,w5],[w30,w0,w37,w1,w2,w5],[w6,w0,w37,w16,w2,w5],[w6,w18,w0,w37,w2,w5],[w6,w0,w37,w1,w11,w5],[w21,w6,w0,w37,w1,w5],[w6,w0,w1,w95,w2,w5],[w190,w6,w0,w1,w2,w5],[w6,w0,w37,w1,w28,w5],[w12,w6,w0,w37,w1,w5],[w6,w0,w4,w252,w2,w5],[w6,w0,w4,w253,w2,w5],[w30,w18,w0,w4,w2,w5],[w6,w0,w4,w1,w125,w5],[w6,w126,w0,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_8 : LevelN true s27_T 5 s27_d_5_8 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 10 [2160442642116002271,16124560324865109908,81]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_9 : List (List Nat) := [[w195,w30,w0,w1,w2,w5],[w6,w30,w0,w16,w2,w5],[w6,w30,w18,w0,w2,w5],[w30,w18,w0,w1,w2,w5],[w30,w18,w0,w2,w5],[w6,w0,w1,w162,w2,w5],[w83,w6,w0,w1,w2,w5],[w6,w30,w0,w1,w125,w5],[w6,w126,w30,w0,w1,w5],[w6,w30,w0,w1,w11,w5],[w21,w6,w30,w0,w1,w5],[w6,w30,w0,w1,w28,w5],[w12,w6,w30,w0,w1,w5],[w6,w0,w254,w1,w2,w5],[w6,w255,w0,w1,w2,w5],[w18,w0,w4,w16,w2,w5],[w6,w0,w16,w9,w2,w5],[w29,w6,w0,w16,w2,w5],[w6,w0,w4,w16,w11,w5],[w21,w6,w0,w4,w16,w5],[w6,w0,w16,w95,w2,w5],[w83,w6,w0,w16,w2,w5],[w6,w0,w4,w16,w28,w5],[w12,w6,w0,w4,w16,w5],[w6,w0,w256,w1,w2,w5],[w6,w0,w257,w1,w2,w5],[w6,w62,w4,w1,w2,w5],[w127,w6,w4,w1,w2,w5],[w6,w0,w94,w1,w2,w5],[w152,w6,w0,w1,w2,w5],[w6,w0,w4,w1,w106,w5],[w6,w128,w0,w4,w1,w5],[w6,w18,w0,w9,w2,w5],[w29,w6,w18,w0,w2,w5],[w6,w18,w62,w4,w2,w5],[w127,w6,w18,w4,w2,w5],[w6,w18,w0,w94,w2,w5],[w152,w6,w18,w0,w2,w5],[w6,w18,w0,w4,w106,w5],[w6,w128,w18,w0,w4,w5],[w6,w18,w0,w4,w11,w5],[w21,w6,w18,w0,w4,w5],[w6,w18,w0,w4,w28,w5],[w12,w6,w18,w0,w4,w5],[w6,w258,w4,w1,w2,w5],[w6,w259,w4,w1,w2,w5],[w6,w0,w260,w1,w2,w5],[w6,w261,w0,w1,w2,w5],[w6,w0,w4,w262,w2,w5],[w6,w263,w0,w4,w2,w5],[w6,w0,w264,w1,w2,w5],[w6,w0,w265,w1,w2,w5],[w6,w0,w4,w266,w2,w5],[w6,w0,w4,w267,w2,w5],[w6,w0,w4,w124,w2,w5],[w268,w6,w0,w4,w2,w5],[w6,w0,w4,w1,w269,w5],[w270,w6,w0,w4,w1,w5],[w6,w69,w4,w1,w11,w5],[w6,w0,w4,w1,w271,w5],[w6,w0,w4,w272,w1,w5],[w104,w6,w4,w1,w11,w5],[w6,w0,w175,w1,w2,w5],[w273,w6,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_9 : LevelN true s27_T 5 s27_d_5_9 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 55 [17563819684591235375,2160724263876710200,13810844194827452261,17316121705097534965,5899603350158001437,5899703545904474622,15345663701705242876,3446933146574910351,16572243019376311282,13779042744921379295,13399827003069122804,14773999391199]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_10 : List (List Nat) := [[w6,w0,w4,w1,w274,w5],[w275,w6,w0,w4,w1,w5],[w6,w4,w1,w24,w11,w5],[w6,w0,w24,w9,w2,w5],[w6,w0,w4,w1,w276,w5],[w6,w0,w4,w1,w277,w5],[w65,w6,w4,w1,w11,w5],[w6,w0,w278,w1,w2,w5],[w6,w279,w0,w1,w2,w5],[w76,w6,w0,w9,w2,w5],[w163,w0,w4,w1,w2,w5],[w347,w0,w4,w1,w2,w5],[w21,w6,w4,w1,w11,w5],[w6,w0,w153,w1,w2,w5],[w129,w6,w0,w1,w2,w5],[w163,w0,w4,w1,w11,w5],[w347,w0,w4,w1,w11,w5],[w6,w4,w1,w11,w5,w56],[w132,w6,w4,w1,w11,w5],[w6,w0,w1,w9,w11,w5],[w29,w6,w0,w1,w11,w5],[w6,w0,w153,w1,w11,w5],[w129,w6,w0,w1,w11,w5],[w6,w0,w4,w1,w27,w5],[w186,w6,w0,w4,w1,w5],[w221,w6,w0,w4,w1,w5],[w6,w0,w96,w4,w1,w5],[w21,w6,w0,w1,w9,w5],[w29,w21,w6,w0,w1,w5],[w6,w0,w4,w1,w222,w5],[w223,w6,w0,w4,w1,w5],[w6,w0,w123,w1,w2,w5],[w133,w6,w0,w1,w2,w5],[w6,w0,w4,w1,w224,w5],[w187,w6,w0,w4,w1,w5],[w6,w0,w4,w1,w225,w5],[w6,w0,w4,w1,w226,w5],[w348,w0,w4,w1,w2,w5],[w38,w0,w4,w1,w2,w5],[w29,w6,w0,w9,w2,w5],[w348,w0,w1,w9,w2,w5],[w6,w38,w0,w1,w2,w5],[w38,w0,w1,w9,w2,w5],[w38,w0,w1,w2,w5],[w6,w0,w9,w2,w5,w13],[w73,w6,w0,w9,w2,w5],[w6,w0,w1,w9,w28,w5],[w12,w6,w0,w1,w9,w5],[w6,w92,w0,w1,w2,w5],[w29,w6,w0,w1,w28,w5],[w12,w29,w6,w0,w1,w5],[w6,w280,w4,w1,w2,w5],[w6,w281,w4,w1,w2,w5],[w6,w0,w4,w147,w2,w5],[w227,w6,w0,w4,w2,w5],[w6,w228,w4,w1,w2,w5],[w134,w6,w4,w1,w2,w5],[w6,w0,w4,w1,w229,w5],[w230,w6,w0,w4,w1,w5],[w6,w0,w4,w1,w231,w5],[w6,w0,w4,w1,w232,w5],[w6,w4,w1,w118,w2,w5],[w282,w6,w4,w1,w2,w5],[w6,w0,w1,w177,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_10 : LevelN true s27_T 5 s27_d_5_10 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 48 [14465416834012411951,3442471945255249659,18258119980466801656,1509074636739043302,17563780108889354799,16103733445774381046,2158193852624534625,12930361639134936903,13783018133195321854,8205511201029860345,44860130041]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_11 : List (List Nat) := [[w283,w6,w0,w1,w2,w5],[w6,w0,w71,w1,w2,w5],[w6,w0,w284,w1,w2,w5],[w6,w0,w1,w188,w2,w5],[w233,w6,w0,w1,w2,w5],[w6,w0,w4,w1,w85,w5],[w78,w6,w0,w4,w1,w5],[w6,w72,w4,w1,w2,w5],[w6,w234,w4,w1,w2,w5],[w6,w0,w235,w1,w2,w5],[w6,w0,w236,w1,w2,w5],[w6,w0,w4,w1,w185,w5],[w6,w0,w4,w1,w237,w5],[w6,w4,w1,w2,w20,w5],[w150,w6,w4,w1,w2,w5],[w12,w6,w0,w4,w1,w28],[w6,w0,w4,w1,w20,w5],[w6,w4,w1,w28,w20,w5],[w6,w4,w1,w20,w5],[w150,w6,w4,w1,w28,w5],[w6,w0,w105,w4,w1,w5],[w107,w8,w4,w1,w11,w5],[w107,w8,w0,w9,w2,w5],[w8,w24,w9,w11,w5],[w74,w8,w4,w1,w11,w5],[w8,w4,w1,w24,w27,w5],[w74,w8,w0,w9,w2,w5],[w182,w0,w4,w1,w2,w5],[w66,w8,w4,w1,w11,w5],[w66,w4,w1,w11,w5],[w8,w4,w1,w27,w5,w56],[w8,w0,w9,w11,w5,w13],[w8,w0,w1,w9,w27,w5],[w34,w0,w4,w1,w11,w5],[w8,w0,w4,w1,w349,w5],[w285,w8,w4,w1,w27,w5],[w163,w0,w4,w1,w27,w5],[w8,w69,w4,w1,w27,w5],[w104,w8,w4,w1,w27,w5],[w65,w8,w4,w1,w27,w5],[w8,w4,w1,w27,w20,w5],[w132,w8,w4,w1,w27,w5],[w29,w8,w0,w1,w27,w5],[w66,w196,w4,w1,w2,w5],[w29,w39,w0,w1,w2,w5],[w39,w0,w167,w1,w2,w5],[w39,w0,w4,w1,w28,w5],[w12,w39,w0,w4,w1,w5],[w34,w0,w4,w9,w2,w5],[w12,w8,w0,w4,w9,w13],[w350,w0,w4,w1,w2,w5],[w338,w0,w1,w9,w2,w5],[w77,w0,w9,w2,w5,w13],[w73,w77,w0,w9,w2,w5],[w40,w77,w0,w1,w2,w5],[w77,w0,w1,w9,w28,w5],[w12,w77,w0,w1,w9,w5],[w146,w39,w0,w9,w2,w5],[w456,w39,w0,w9,w2,w5],[w39,w0,w9,w2,w5,w13],[w73,w39,w0,w9,w2,w5],[w39,w0,w1,w51,w2,w5],[w39,w0,w1,w9,w28,w5],[w12,w39,w0,w1,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_11 : LevelN true s27_T 5 s27_d_5_11 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 106 [16124566109327851359,14347900648830140241,2160249377228943839,17739669165430661015,15059210028886769595,18157250351212731420,2028904556306210588,2890746498351595999,17423758366510808735,13965326842205255709,2161622186316451521,16072815491076112248,6655344011538186881,9358365805255974892,18123012421810307530,68052955825162269,2519605627982873055,17478996927771087327,3411791128966412573,7574476856633138674,10511167854499566047,12186176000490020344,2157417499836781023,761635522678480872]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_12 : List (List Nat) := [[w8,w0,w96,w1,w9,w5],[w21,w8,w0,w9,w5,w13],[w34,w8,w0,w9,w2,w5],[w34,w0,w9,w2,w5,w13],[w34,w0,w9,w2,w5],[w8,w0,w51,w9,w2,w13],[w40,w8,w0,w9,w2,w13],[w8,w0,w9,w28,w5,w13],[w12,w8,w0,w9,w5,w13],[w12,w8,w0,w9,w13],[w8,w0,w9,w85,w5,w13],[w78,w8,w0,w9,w5,w13],[w350,w0,w1,w9,w2,w5],[w8,w1,w9,w20,w5],[w29,w79,w0,w1,w2,w5],[w79,w0,w167,w1,w2,w5],[w79,w0,w4,w1,w28,w5],[w12,w79,w0,w4,w1,w5],[w12,w34,w8,w0,w4,w1],[w41,w34,w0,w4,w2,w5],[w12,w34,w0,w4,w1,w13],[w34,w0,w4,w1,w85,w5],[w78,w34,w0,w4,w1,w5],[w34,w0,w457,w1,w2,w5],[w34,w458,w0,w1,w2,w5],[w21,w34,w0,w4,w1,w5],[w34,w0,w1,w9,w2,w5],[w29,w34,w0,w1,w2,w5],[w154,w34,w0,w4,w2,w5],[w34,w0,w4,w197,w2,w5],[w34,w0,w4,w1,w28,w5],[w12,w34,w0,w4,w1,w5],[w8,w0,w96,w4,w1,w13],[w12,w41,w8,w0,w4,w13],[w8,w4,w1,w20,w5,w13],[w8,w4,w1,w81,w5,w13],[w41,w8,w0,w96,w4,w1],[w41,w8,w4,w1,w20,w5],[w107,w8,w3,w9,w11,w7],[w47,w8,w3,w9,w11,w7],[w3,w50,w1,w20,w7,w5],[w3,w0,w4,w25,w27,w7],[w12,w3,w0,w25,w52,w7],[w3,w4,w25,w20,w7,w5],[w10,w23,w0,w1,w2,w5],[w10,w35,w4,w1,w20,w5],[w82,w3,w0,w59,w2,w5],[w10,w3,w24,w9,w11,w5],[w23,w0,w24,w2,w7,w5],[w23,w0,w1,w11,w7,w5],[w29,w23,w0,w2,w7,w5],[w15,w23,w0,w1,w2,w5],[w111,w23,w0,w2,w7,w5],[w76,w23,w0,w2,w7,w5],[w21,w23,w0,w1,w7,w5],[w23,w0,w2,w7,w5,w13],[w73,w23,w0,w2,w7,w5],[w23,w0,w1,w28,w7,w5],[w12,w23,w0,w1,w7,w5],[w10,w12,w3,w0,w9,w13],[w10,w3,w1,w9,w20,w5],[w3,w4,w1,w11,w189,w5],[w3,w0,w9,w2,w189,w5],[w47,w3,w9,w11,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_12 : LevelN true s27_T 5 s27_d_5_12 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 111 [1881924797332910191,17627615857208369631,11664225146442308125,729011951387680246,2161122616757976511,13771125704147975977,18055457817513550286,13783862541750835741,14119399845856665055,11465070057236848412,9867881310920158199,2159316707847376412,11664298974275297050,16139245176082800116,16136959448640778401,8064818555240968625,13828898559185591792,4320068457975234479,18152090308469522239,17487227702996865759,12817028064398663556,17420399047232793335,10024441788439996973,17825012279523189471,699165]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_13 : List (List Nat) := [[w47,w3,w4,w1,w27,w7],[w74,w3,w9,w11,w7,w5],[w3,w24,w9,w27,w7,w5],[w3,w24,w9,w27,w7],[w74,w3,w4,w1,w27,w7],[w339,w3,w4,w1,w27,w7],[w3,w0,w9,w27,w7,w13],[w3,w0,w9,w27,w351,w7],[w3,w0,w4,w459,w27,w7],[w340,w3,w0,w4,w1,w27],[w352,w3,w0,w4,w2,w5],[w12,w22,w0,w4,w7,w13],[w22,w0,w1,w2,w109,w5],[w82,w48,w0,w68,w2,w5],[w168,w22,w0,w9,w2,w5],[w15,w22,w0,w135,w2,w5],[w15,w460,w0,w1,w2,w5],[w352,w3,w0,w9,w2,w5],[w15,w22,w0,w2,w5,w13],[w40,w22,w0,w2,w7,w13],[w12,w22,w0,w9,w7,w13],[w82,w15,w22,w0,w2,w5],[w353,w15,w22,w0,w2,w5],[w73,w15,w22,w0,w2,w5],[w15,w22,w0,w1,w28,w5],[w15,w12,w22,w0,w1,w5],[w22,w1,w9,w20,w7,w5],[w82,w49,w0,w9,w2,w5],[w353,w49,w0,w9,w2,w5],[w461,w0,w1,w9,w2,w5],[w49,w0,w9,w2,w5,w13],[w73,w49,w0,w9,w2,w5],[w49,w0,w1,w9,w28,w5],[w12,w49,w0,w1,w9,w5],[w15,w3,w0,w51,w2,w13],[w15,w12,w3,w0,w9,w13],[w15,w3,w1,w9,w20,w5],[w93,w0,w2,w7,w5,w13],[w17,w46,w0,w9,w2,w5],[w17,w12,w3,w0,w9,w13],[w17,w3,w0,w9,w85,w5],[w17,w78,w3,w0,w9,w5],[w3,w0,w96,w9,w7,w13],[w3,w9,w20,w7,w5,w13],[w3,w9,w81,w7,w5,w13],[w3,w1,w51,w9,w20,w7],[w40,w3,w1,w9,w20,w7],[w40,w3,w1,w9,w462,w7],[w17,w3,w4,w1,w81,w5],[w10,w3,w112,w58,w1,w11],[w10,w3,w112,w4,w32,w11],[w3,w113,w25,w52,w11,w7],[w6,w3,w112,w4,w1,w11],[w6,w3,w0,w58,w16,w2],[w6,w18,w3,w0,w58,w2],[w6,w3,w0,w58,w1,w11],[w21,w6,w3,w0,w58,w1],[w6,w3,w0,w1,w130,w2],[w99,w6,w0,w1,w2,w7],[w10,w286,w0,w1,w2,w7],[w6,w87,w3,w0,w16,w2],[w6,w87,w18,w3,w0,w2],[w6,w3,w0,w1,w219,w2],[w111,w6,w3,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_13 : LevelN true s27_T 5 s27_d_5_13 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 106 [12155742310222180831,2890736189912776095,6498125478630645675,2160244258620895951,3661194477313174475,2160797495706123935,9956883040509311981,15789043864689421115,16085620016322447215,17478997898433904305,17297233252861294877,10304730586125562531,17561384188154606521,17568518154453203864,14950857808615005213,13241110649078271747,11249420955798968563,18291864526325153567,10329857844368587565,16139763840624500216,6583009605689669042,775146679703460748]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_14 : List (List Nat) := [[w6,w87,w3,w0,w1,w11],[w21,w6,w87,w3,w0,w1],[w10,w463,w0,w1,w2,w7],[w6,w3,w0,w32,w9,w2],[w29,w6,w3,w0,w32,w2],[w10,w23,w0,w25,w2,w7],[w10,w23,w3,w0,w32,w2],[w10,w354,w3,w0,w32,w2],[w355,w3,w4,w32,w11,w7],[w23,w3,w0,w32,w11,w7],[w15,w23,w3,w0,w32,w2],[w21,w23,w3,w0,w32,w7],[w6,w3,w0,w37,w32,w2],[w6,w30,w3,w0,w32,w2],[w6,w3,w0,w4,w32,w11],[w21,w6,w3,w0,w4,w32],[w6,w3,w0,w32,w130,w2],[w111,w6,w3,w0,w32,w2],[w10,w286,w0,w25,w2,w7],[w10,w3,w198,w52,w11,w7],[w23,w3,w0,w25,w2,w7],[w114,w3,w0,w32,w2,w7],[w286,w3,w0,w25,w2,w7],[w464,w3,w0,w32,w2,w7],[w6,w64,w3,w0,w37,w2],[w6,w30,w64,w3,w0,w2],[w6,w64,w3,w0,w356,w2],[w357,w6,w0,w115,w2,w7],[w6,w64,w3,w0,w4,w11],[w21,w6,w64,w3,w0,w4],[w10,w465,w23,w0,w2,w7],[w6,w3,w0,w4,w1,w466],[w467,w6,w0,w4,w1,w7],[w6,w358,w3,w4,w1,w11],[w6,w3,w0,w356,w1,w2],[w357,w6,w0,w1,w2,w7],[w6,w64,w3,w0,w9,w2],[w29,w6,w64,w3,w0,w2],[w10,w30,w18,w0,w2,w7],[w6,w23,w3,w0,w1,w2],[w10,w38,w0,w1,w2,w7],[w114,w6,w0,w1,w2,w7],[w10,w35,w3,w24,w9,w11],[w10,w23,w0,w24,w2,w7],[w10,w23,w0,w1,w11,w7],[w10,w29,w23,w0,w2,w7],[w10,w23,w0,w115,w2,w7],[w10,w111,w23,w0,w2,w7],[w10,w76,w23,w0,w2,w7],[w10,w21,w23,w0,w1,w7],[w10,w3,w199,w9,w11,w7],[w10,w200,w3,w9,w11,w7],[w47,w23,w3,w0,w2,w7],[w10,w3,w24,w59,w11,w7],[w23,w3,w24,w11,w7],[w10,w47,w3,w9,w11,w7],[w10,w75,w4,w1,w11,w7],[w47,w3,w0,w59,w2,w7],[w10,w75,w0,w9,w2,w7],[w287,w0,w1,w59,w2,w7],[w23,w3,w0,w1,w2,w109],[w288,w23,w3,w0,w2,w7],[w359,w3,w75,w4,w11,w7],[w3,w75,w9,w11,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_14 : LevelN true s27_T 5 s27_d_5_14 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 64 [3153046865562026463,16079736193576467743,14925763363166417952,14708189867670187518,17920631199099838250,17893379611671125021,211721288866068781,14708177832025914655,3027245987893476639,18166957680033013234,3441276837718573535,15123083279305203490,6048989585439342369,1343]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_15 : List (List Nat) := [[w145,w3,w75,w0,w2,w7],[w360,w0,w4,w1,w2,w7],[w168,w3,w0,w9,w2,w88],[w15,w3,w0,w135,w2,w88],[w168,w122,w3,w0,w9,w2],[w15,w122,w3,w0,w135,w2],[w108,w55,w0,w1,w2,w7],[w360,w0,w1,w9,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_15 : LevelN true s27_T 5 s27_d_5_15 := levelStep_fast (nl := 235) (nx := s27_x_4) (decHints s27_P 1 [119263]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := ((((s27_d_5_0 ++ s27_d_5_1) ++ (s27_d_5_2 ++ s27_d_5_3)) ++ ((s27_d_5_4 ++ s27_d_5_5) ++ (s27_d_5_6 ++ s27_d_5_7))) ++ (((s27_d_5_8 ++ s27_d_5_9) ++ (s27_d_5_10 ++ s27_d_5_11)) ++ ((s27_d_5_12 ++ s27_d_5_13) ++ (s27_d_5_14 ++ s27_d_5_15))))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_5_0 s27_l_5_1) (LevelN_append s27_l_5_2 s27_l_5_3)) (LevelN_append (LevelN_append s27_l_5_4 s27_l_5_5) (LevelN_append s27_l_5_6 s27_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s27_l_5_8 s27_l_5_9) (LevelN_append s27_l_5_10 s27_l_5_11)) (LevelN_append (LevelN_append s27_l_5_12 s27_l_5_13) (LevelN_append s27_l_5_14 s27_l_5_15))))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 968 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w6,w3,w0,w4,w1,w2,w60],[w67,w8,w0,w4,w1,w2,w5],[w8,w3,w4,w1,w11,w5,w60],[w97,w8,w0,w1,w2,w7,w5],[w6,w0,w53,w4,w1,w2,w5],[w8,w53,w4,w1,w11,w5],[w97,w8,w0,w1,w2,w5],[w67,w8,w3,w4,w1,w11,w7],[w10,w86,w0,w4,w1,w2,w5],[w10,w3,w4,w1,w11,w5,w60],[w10,w289,w3,w0,w1,w2,w5],[w67,w3,w4,w1,w11,w7,w5],[w67,w3,w4,w1,w11,w5],[w3,w53,w4,w1,w27,w7,w5],[w3,w53,w4,w1,w27,w7],[w468,w3,w0,w4,w1,w2,w5],[w10,w3,w0,w4,w32,w2,w60],[w3,w53,w4,w25,w11,w7],[w10,w35,w3,w4,w1,w11,w60],[w10,w97,w35,w0,w1,w2,w7],[w10,w86,w0,w50,w1,w2,w7],[w10,w3,w50,w1,w11,w7,w60],[w10,w86,w0,w4,w25,w2,w7],[w10,w3,w4,w25,w11,w7,w60],[w10,w289,w3,w0,w25,w2,w7],[w3,w53,w4,w32,w11,w7],[w67,w3,w0,w4,w32,w2,w7],[w10,w86,w3,w4,w1,w11,w7],[w10,w66,w0,w4,w1,w2,w7],[w10,w86,w4,w1,w11,w7],[w3,w290,w0,w4,w25,w2,w7],[w361,w3,w0,w4,w25,w2,w7],[w6,w3,w0,w4,w1,w2,w136],[w137,w8,w0,w4,w1,w2,w5],[w6,w0,w4,w116,w1,w2,w5],[w169,w8,w0,w4,w1,w2,w5],[w12,w8,w0,w4,w116,w1,w5],[w10,w170,w0,w4,w1,w2,w5],[w469,w3,w0,w4,w1,w2,w5],[w12,w291,w0,w4,w1,w7,w5],[w137,w12,w3,w0,w4,w1,w5],[w10,w170,w0,w4,w25,w2,w7],[w10,w170,w0,w4,w115,w2,w7],[w10,w79,w0,w4,w1,w2,w7],[w3,w0,w4,w470,w2,w7,w5],[w292,w3,w0,w4,w25,w2,w7],[w292,w3,w0,w4,w115,w2,w7],[w17,w3,w0,w4,w362,w2],[w6,w3,w0,w4,w1,w2,w26],[w17,w8,w0,w4,w1,w2,w5],[w8,w3,w0,w9,w2,w5,w26],[w6,w0,w4,w1,w19,w2,w5],[w8,w0,w4,w1,w19,w11,w5],[w21,w8,w0,w4,w1,w19,w5],[w8,w0,w4,w19,w9,w2,w5],[w8,w0,w19,w9,w2,w5],[w41,w8,w0,w4,w19,w2,w5],[w8,w0,w4,w1,w19,w28,w5],[w12,w8,w0,w4,w1,w19,w5],[w8,w3,w0,w19,w9,w11,w7],[w39,w3,w0,w19,w9,w2,w7],[w15,w8,w3,w0,w9,w2,w26],[w21,w8,w3,w0,w19,w9,w7],[w8,w3,w0,w9,w2,w7,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 288 [17689887882993443569,13556960446319148194,14929200044067779423,18152900670128312002,18094544920054078700,10588457292776074491,4560740142049900415,17853601295838762999,6337887922917003155,13078438969270056159,13033263375968320700,5749955417068976823,2446336392014287607,12326012787238095819,120378054826663883,12343789093286578255,4574314971114418176,5759268269595492360,8808965339611076600,13033306975177732715,5708013991233271549,12896953637383900670,18099750552014860288,12109911980294275272,16121565024012448991,11813162272660835764,15266280519180415359,4260673201171314611,13946958911279010319,17929328054245377477,7715057647748148065,17382924693358949088,13483562115054604106,2035543450681957118,17489218068460777788,4340559624741330010,14935890346598460395,8874867837490893563,3398822623642861324,14120961043939250870,964271]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w17,w8,w3,w0,w9,w2,w7],[w34,w3,w0,w4,w1,w2,w7],[w10,w46,w0,w4,w1,w2,w5],[w10,w3,w0,w9,w2,w5,w26],[w3,w0,w19,w9,w11,w7,w5],[w63,w0,w4,w1,w11,w7,w5],[w17,w3,w0,w4,w1,w11,w5],[w3,w0,w4,w1,w19,w27,w7],[w17,w3,w0,w4,w9,w2,w5],[w22,w0,w4,w2,w7,w5,w26],[w3,w0,w4,w19,w51,w2,w7],[w22,w0,w19,w9,w2,w7,w5],[w15,w3,w0,w9,w2,w5,w26],[w21,w3,w0,w19,w9,w7,w5],[w63,w0,w9,w2,w7,w5,w26],[w17,w3,w0,w19,w9,w2,w5],[w17,w3,w0,w9,w2,w7,w5],[w17,w3,w0,w9,w2,w5],[w22,w0,w9,w2,w7,w5,w26],[w15,w3,w0,w19,w9,w2,w5],[w3,w0,w19,w51,w9,w2,w7],[w40,w3,w0,w19,w9,w2,w7],[w3,w0,w19,w9,w28,w7,w5],[w12,w3,w0,w19,w9,w7,w5],[w17,w100,w3,w0,w4,w2,w5],[w17,w41,w3,w0,w4,w2,w5],[w12,w41,w3,w0,w4,w19,w7],[w341,w3,w0,w4,w1,w2,w5],[w21,w63,w0,w4,w1,w7,w5],[w63,w0,w4,w1,w28,w7,w5],[w12,w63,w0,w4,w1,w7,w5],[w17,w3,w0,w293,w1,w2,w5],[w17,w3,w0,w363,w1,w2,w5],[w17,w3,w0,w4,w25,w2,w5],[w17,w21,w3,w0,w4,w1,w5],[w17,w3,w0,w4,w1,w28,w5],[w17,w12,w3,w0,w4,w1,w5],[w10,w35,w3,w0,w9,w2,w26],[w10,w3,w0,w19,w9,w11,w7],[w23,w3,w0,w4,w2,w7,w26],[w23,w3,w0,w9,w2,w7,w26],[w23,w3,w0,w2,w7,w26],[w10,w48,w0,w19,w9,w2,w7],[w10,w21,w3,w0,w19,w9,w7],[w10,w3,w0,w9,w2,w7,w13],[w10,w46,w0,w50,w1,w2,w7],[w10,w3,w0,w52,w2,w7,w26],[w10,w46,w0,w171,w1,w2,w7],[w10,w3,w0,w149,w2,w7,w26],[w10,w46,w0,w4,w25,w2,w7],[w10,w63,w0,w9,w2,w7,w26],[w10,w46,w3,w0,w9,w2,w7],[w10,w46,w0,w9,w2,w7,w26],[w10,w34,w0,w4,w1,w2,w7],[w17,w34,w3,w0,w4,w1,w2],[w10,w46,w0,w471,w1,w2,w7],[w10,w46,w472,w0,w1,w2,w7],[w10,w46,w0,w4,w32,w2,w7],[w10,w46,w0,w4,w1,w11,w7],[w10,w21,w46,w0,w4,w1,w7],[w10,w46,w0,w4,w9,w2,w7],[w10,w46,w0,w9,w2,w7],[w10,w3,w0,w9,w11,w7,w26],[w23,w3,w0,w4,w19,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 264 [12669734107911020790,13185499565542855670,8010122201603761147,3205140998682270470,17704248046062563276,16092540114774056855,9190422241537581136,5619875649054503866,14047767715642466205,13092134524950934960,7842139055515307518,17563692060105903024,9180009837839130400,1233411661344607739,11500775559010319887,12744327010848704241,5616554225941226738,5739826393629728941,1971234244739928819,13960270917183614811,1287849570636744445,4352153502396315084,12667601444792991499,18286234754275395017,18228072644140240774,1105206678408793129,4679480045894044964,14919595713118228237,17973857261171568863,12559961227819556817,13712881209274666027,6854585252726956278,10805840874620673800,16070725701061701739,17434805982736941028,12610236226780946387,11958076312423272203,16424682677115024607,2157382229296369887,2491510713031384851,7473649567977370847,16626]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w138,w3,w0,w9,w2,w7,w26],[w10,w3,w0,w59,w2,w7,w26],[w23,w3,w0,w19,w9,w2,w7],[w23,w3,w0,w19,w2,w7],[w10,w22,w0,w9,w2,w7,w26],[w10,w48,w0,w9,w2,w7,w26],[w10,w21,w3,w0,w9,w7,w26],[w10,w3,w0,w68,w9,w2,w26],[w10,w15,w3,w0,w9,w2,w26],[w17,w3,w0,w9,w11,w7],[w17,w3,w0,w4,w98,w2,w7],[w148,w3,w0,w4,w2,w7],[w3,w0,w19,w9,w2,w7,w88],[w108,w3,w0,w9,w2,w7,w26],[w15,w3,w0,w68,w2,w26],[w17,w22,w3,w0,w9,w2,w7],[w15,w22,w3,w0,w19,w2,w7],[w22,w0,w19,w9,w2,w7,w88],[w108,w3,w0,w68,w9,w2,w26],[w17,w22,w0,w9,w2,w7],[w15,w22,w0,w19,w2,w7],[w3,w55,w0,w9,w2,w7,w26],[w49,w3,w0,w9,w2,w7,w26],[w15,w22,w3,w0,w2,w7,w26],[w17,w48,w3,w0,w9,w2,w7],[w138,w15,w3,w0,w9,w2,w26],[w15,w3,w55,w0,w9,w2,w26],[w40,w15,w3,w0,w9,w2,w26],[w15,w49,w3,w0,w9,w2,w26],[w15,w22,w3,w0,w2,w26],[w17,w48,w0,w9,w2,w7],[w17,w3,w0,w364,w9,w2,w7],[w17,w3,w0,w19,w98,w2,w7],[w93,w3,w0,w2,w7,w26],[w168,w17,w3,w0,w9,w2,w7],[w17,w3,w0,w52,w2,w7],[w17,w3,w0,w98,w9,w2,w7],[w17,w3,w0,w98,w2,w7],[w17,w21,w3,w0,w9,w7],[w17,w3,w0,w68,w9,w2,w7],[w17,w15,w3,w0,w9,w2,w7],[w15,w3,w0,w19,w68,w2,w7],[w3,w0,w19,w9,w201,w2,w7],[w148,w3,w0,w68,w9,w2,w7],[w148,w3,w0,w9,w2,w7],[w3,w55,w0,w19,w9,w2,w7],[w17,w473,w3,w0,w4,w2,w7],[w17,w3,w0,w149,w2,w7],[w3,w0,w4,w365,w2,w7,w13],[w61,w3,w0,w4,w1,w27,w7],[w12,w61,w3,w0,w4,w7,w13],[w202,w3,w0,w50,w1,w2,w7],[w202,w3,w0,w171,w1,w2,w7],[w202,w3,w0,w4,w25,w2,w7],[w10,w8,w4,w1,w24,w11,w7],[w10,w8,w0,w24,w9,w2,w7],[w10,w8,w0,w1,w9,w11,w7],[w10,w39,w0,w4,w1,w2,w7],[w10,w39,w0,w1,w9,w2,w7],[w10,w21,w8,w0,w1,w9,w7],[w6,w0,w131,w4,w1,w2,w5],[w8,w131,w4,w1,w11,w5],[w220,w8,w0,w1,w2,w5],[w6,w0,w4,w203,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 407 [13712897661435512335,17698877301298427407,2158806697715421005,1139970491376996179,16714387650465706227,18108933370868268319,5827379423390663209,1077731587981801979,8787098969296838491,6583055331389202210,8863097600107784827,4251405697027600384,4058827763200123,482413346418525872,2316555691447153195,17727821606047450591,16072557479222996301,2160375280875603717,17485211325482119107,17438147948600221578,16078061011217150488,156836398834252293,916851163986672,10312726923183407583,15007152787285089777,17448580344116817184,14939598784295903089,18086263547827893757,423092362633351647,14047309837907233270,2365110453944880955,11460998026545597938,3317255026570868472,18081954423743059423,16068846084551471104,1080875658396955669,6980298363794157571,17752958859674132992,2013109449492811597,17645024114540344847,17296819518676387065,5618714424718131243,6980310086130270335,6921542105030582016,12278752251322162944,938401623682703104,2158034558593339871,1082752661913122532,9164268953250980086,14656611008963890684,6996182845164466719,18121464465372200011,5899641825128930399,3223499833071319280,13745249603301616876,12811557615221984975,2025753714010017727,13839540746928781615,50931]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w366,w8,w0,w4,w1,w2,w5],[w12,w8,w0,w4,w203,w1,w5],[w6,w0,w4,w1,w43,w2,w5],[w8,w0,w4,w1,w43,w11,w5],[w21,w8,w0,w4,w1,w43,w5],[w8,w0,w4,w43,w9,w2,w5],[w8,w0,w43,w9,w2,w5],[w41,w8,w0,w4,w43,w2,w5],[w164,w8,w0,w4,w1,w2,w5],[w8,w0,w4,w1,w43,w28,w5],[w12,w8,w0,w4,w1,w43,w5],[w8,w3,w0,w43,w9,w11,w7],[w39,w3,w0,w43,w9,w2,w7],[w21,w8,w3,w0,w43,w9,w7],[w3,w0,w43,w9,w2,w7,w5],[w3,w0,w4,w16,w2,w7,w5],[w6,w3,w0,w4,w1,w28,w7],[w12,w6,w3,w0,w4,w1,w7],[w6,w3,w0,w37,w1,w2,w7],[w6,w30,w3,w0,w1,w2,w7],[w6,w3,w0,w4,w16,w2,w7],[w6,w18,w3,w0,w4,w2,w7],[w165,w6,w3,w0,w4,w1,w2],[w367,w6,w3,w0,w4,w1,w2],[w82,w6,w3,w0,w4,w1,w2],[w6,w3,w0,w4,w1,w2,w368],[w369,w6,w3,w0,w4,w1,w2],[w6,w0,w4,w1,w2,w5],[w6,w3,w0,w4,w1,w11,w7],[w21,w6,w3,w0,w4,w1,w7],[w6,w3,w0,w1,w9,w2,w7],[w29,w6,w3,w0,w1,w2,w7],[w8,w3,w0,w4,w1,w27,w7],[w6,w3,w0,w37,w1,w2,w5],[w6,w30,w3,w0,w1,w2,w5],[w6,w3,w0,w4,w16,w2,w5],[w6,w18,w3,w0,w4,w2,w5],[w165,w6,w0,w4,w1,w2,w5],[w367,w6,w0,w4,w1,w2,w5],[w82,w6,w0,w4,w1,w2,w5],[w6,w0,w4,w1,w2,w474,w5],[w369,w6,w0,w4,w1,w2,w5],[w6,w3,w0,w4,w1,w11,w5],[w21,w6,w3,w0,w4,w1,w5],[w6,w3,w196,w0,w4,w1,w2],[w6,w3,w0,w4,w1,w2,w56],[w132,w6,w3,w0,w4,w1,w2],[w110,w6,w3,w0,w4,w1,w2],[w6,w3,w0,w1,w9,w2,w5],[w29,w6,w3,w0,w1,w2,w5],[w6,w3,w0,w167,w4,w1,w2],[w6,w3,w0,w4,w1,w2,w101],[w294,w6,w3,w0,w4,w1,w2],[w102,w6,w3,w0,w4,w1,w2],[w6,w3,w0,w4,w197,w1,w2],[w6,w3,w0,w4,w1,w2,w13],[w73,w6,w3,w0,w4,w1,w2],[w41,w6,w3,w0,w4,w1,w2],[w6,w3,w0,w4,w1,w28,w2],[w6,w3,w0,w4,w1,w28,w5],[w6,w3,w0,w4,w1,w28],[w6,w3,w0,w4,w1,w2,w191],[w295,w6,w3,w0,w4,w1,w2],[w12,w6,w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 268 [17026973647713832252,16999702940672626620,2025605111710654251,13829405724718527631,4363377938578873845,6629107198576162335,5899677944279486943,11460360074109321422,2250499003818291898,4290963934421934587,17641270304341917531,12735440603567275888,17724935601834102566,17440241654778215791,17924181318115274681,16092309232080064998,4576498828402826849,17766516909103444244,5617590140919439316,18027650866277113850,1112219843126393062,3881870117125087046,12891023962558493366,10516503038363293184,4367353033591421711,7060165884181377503,8205536149087285727,15500825646516390390,4546629503997593055,14015728814993161213,8385125671320424277,18011445083440906719,2158733336082088415,9358260252107202456,16725803325370932731,16095476979775537631,6553179320787531649,17551054590529127903,7574478178188478749,11033247967528587743,18199573555345789407,17339385596635221770,16080698347146385949,2158809576787276705,2161375822657740650,17712586454376338745,5124518581865549580,1944604610508845535,2161624329238737535,10511252125310377739,13904063388120063476]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_4 : List (List Nat) := [[w12,w6,w3,w0,w4,w1,w5],[w12,w6,w3,w0,w4,w1],[w296,w6,w3,w0,w4,w1,w2],[w6,w3,w0,w84,w4,w1,w2],[w166,w6,w3,w0,w4,w1,w2],[w6,w151,w3,w0,w4,w1,w2],[w194,w6,w3,w0,w4,w1,w2],[w6,w3,w0,w4,w37,w1,w2],[w6,w3,w0,w37,w1,w2],[w297,w6,w3,w0,w4,w1,w2],[w6,w30,w3,w0,w4,w1,w2],[w6,w30,w3,w0,w1,w2],[w195,w6,w3,w0,w4,w1,w2],[w6,w3,w0,w4,w1,w16,w2],[w6,w3,w0,w4,w16,w2],[w164,w6,w3,w0,w4,w1,w2],[w6,w18,w3,w0,w4,w1,w2],[w6,w18,w3,w0,w4,w2],[w298,w6,w3,w0,w4,w1,w2],[w6,w3,w0,w4,w1,w2,w192],[w193,w6,w3,w0,w4,w1,w2],[w6,w299,w3,w0,w4,w1,w2],[w6,w3,w69,w0,w4,w1,w2],[w6,w3,w0,w4,w36,w1,w2],[w300,w6,w3,w0,w4,w1,w2],[w104,w6,w3,w0,w4,w1,w2],[w6,w3,w301,w0,w4,w1,w2],[w6,w3,w0,w4,w1,w24,w2],[w65,w6,w3,w0,w4,w1,w2],[w76,w6,w3,w0,w4,w1,w2],[w6,w3,w302,w0,w4,w1,w2],[w6,w3,w0,w4,w1,w2,w11],[w6,w3,w0,w4,w1,w11],[w303,w6,w3,w0,w4,w1,w2],[w21,w6,w3,w0,w4,w1,w2],[w21,w6,w3,w0,w4,w1],[w6,w3,w0,w89,w4,w1,w2],[w6,w3,w0,w4,w1,w9,w2],[w6,w3,w0,w1,w9,w2],[w29,w6,w3,w0,w4,w1,w2],[w29,w6,w3,w0,w1,w2],[w154,w6,w3,w0,w4,w1,w2],[w6,w3,w0,w117,w4,w1,w2],[w6,w3,w0,w4,w1,w2,w155],[w304,w6,w3,w0,w4,w1,w2],[w176,w6,w3,w0,w4,w1,w2],[w6,w3,w0,w4,w33,w1,w2],[w6,w3,w0,w4,w1,w2,w14],[w31,w6,w3,w0,w4,w1,w2],[w54,w6,w3,w0,w4,w1,w2],[w47,w8,w0,w4,w1,w2,w5],[w8,w3,w4,w1,w24,w11,w5],[w8,w3,w0,w24,w9,w2,w5],[w8,w3,w4,w1,w11,w5,w56],[w8,w3,w0,w1,w9,w11,w5],[w8,w3,w0,w4,w1,w27,w5],[w66,w3,w0,w4,w1,w2,w5],[w133,w8,w3,w0,w1,w2,w5],[w39,w3,w0,w4,w1,w2,w5],[w15,w8,w0,w4,w1,w2,w5],[w39,w3,w0,w1,w9,w2,w5],[w15,w8,w0,w1,w9,w2,w5],[w21,w8,w3,w0,w1,w9,w5],[w8,w3,w0,w9,w2,w5,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_4 : LevelN true s27_T 6 s27_d_6_4 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 268 [2160618599091651199,13806906227579395899,6421566209713970682,2157979710306882015,12817116025345662827,2160516017953644025,12817221578562592715,17722035901792263679,1145589751628036495,13969985852840867327,11249420955803196918,18141026999959470559,13970126590329211933,2161551722979258622,15122838088164958204,6709788202082573810,15122943641289937375,15122996418040513272,2270644145361788411,14934780522455113206,17086091639158283772,16275743100106691039,16275778284670656753,7934768468959567347,18005918586685088223,7790651414262108064,18150033912199434719,16135867491168538141,17388945576587821025,16091112927190265629,17390634428058695153,16118134550724316957,2161149339762555889,206884305449902063,4624619586038279665,17799034281502507743,16113930014249943085,3313808060839754498,1359917822788165600,3176429800068820464,17852795709728403935,3174789234009529629,206937081740713772,84994863921114616,17659422559909909215,84987931834212653,17924853621325786924,16077602170720972061,17947653057717073682,16108845880250936152,206931574270065089,8155441762629856761,1359965239127498589,7562310215013309947,1359979464105254749,3313544175554735604,2512992296934498257,3615812307433696752,14412327301590295263,2058195567779929598,3311132947653715423,3543758754215681906,9358318336452066076,3310451119596991733,3399068914175565682,16072569625893625334,3310869063517075218,195910433038242]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_5 : List (List Nat) := [[w8,w3,w0,w1,w9,w28,w5],[w12,w8,w3,w0,w1,w9,w5],[w12,w29,w8,w3,w0,w1,w5],[w79,w3,w0,w4,w1,w2,w5],[w134,w8,w3,w4,w1,w2,w5],[w34,w3,w0,w4,w1,w2,w5],[w12,w8,w3,w0,w4,w1,w13],[w12,w41,w8,w3,w0,w4,w1],[w8,w3,w0,w105,w4,w1,w5],[w6,w8,w0,w37,w1,w2,w5],[w8,w0,w37,w1,w2,w5],[w6,w30,w8,w0,w1,w2,w5],[w6,w8,w0,w4,w16,w2,w5],[w8,w0,w4,w1,w16,w2,w5],[w8,w0,w4,w16,w2,w5],[w6,w18,w8,w0,w4,w2,w5],[w285,w6,w0,w4,w1,w2,w5],[w345,w6,w0,w4,w1,w2,w5],[w146,w6,w0,w4,w1,w2,w5],[w6,w0,w4,w1,w2,w475,w5],[w476,w6,w0,w4,w1,w2,w5],[w6,w8,w0,w4,w1,w11,w5],[w21,w6,w8,w0,w4,w1,w5],[w6,w8,w196,w0,w4,w1,w2],[w6,w8,w0,w4,w1,w2,w56],[w132,w6,w8,w0,w4,w1,w2],[w110,w6,w8,w0,w4,w1,w2],[w6,w8,w0,w1,w9,w2,w5],[w29,w6,w8,w0,w1,w2,w5],[w6,w8,w0,w167,w4,w1,w2],[w6,w8,w0,w4,w1,w2,w101],[w294,w6,w8,w0,w4,w1,w2],[w102,w6,w8,w0,w4,w1,w2],[w6,w8,w0,w4,w197,w1,w2],[w6,w8,w0,w4,w1,w2,w13],[w73,w6,w8,w0,w4,w1,w2],[w41,w6,w8,w0,w4,w1,w2],[w6,w8,w0,w4,w1,w28,w2],[w6,w8,w0,w4,w1,w28,w5],[w6,w8,w0,w4,w1,w28],[w6,w8,w0,w4,w1,w2,w191],[w295,w6,w8,w0,w4,w1,w2],[w12,w6,w8,w0,w4,w1,w2],[w12,w6,w8,w0,w4,w1,w5],[w12,w6,w8,w0,w4,w1],[w296,w6,w8,w0,w4,w1,w2],[w6,w8,w0,w84,w4,w1,w2],[w166,w6,w8,w0,w4,w1,w2],[w6,w151,w8,w0,w4,w1,w2],[w194,w6,w8,w0,w4,w1,w2],[w6,w8,w0,w4,w37,w1,w2],[w6,w8,w0,w37,w1,w2],[w297,w6,w8,w0,w4,w1,w2],[w6,w30,w8,w0,w4,w1,w2],[w6,w30,w8,w0,w1,w2],[w195,w6,w8,w0,w4,w1,w2],[w6,w8,w0,w4,w1,w16,w2],[w6,w8,w0,w4,w16,w2],[w164,w6,w8,w0,w4,w1,w2],[w6,w18,w8,w0,w4,w1,w2],[w6,w18,w8,w0,w4,w2],[w298,w6,w8,w0,w4,w1,w2],[w6,w8,w0,w4,w1,w2,w192],[w193,w6,w8,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_5 : LevelN true s27_T 6 s27_d_6_5 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 368 [18168329158436098527,16118996584488720669,13339098115273201553,3312998819758214929,2512857949804879826,4340095601585032699,17308142549184946911,18329633960106070829,10227941054071250640,3314384631976112863,3665775262944124755,3314285605900398072,3313874590856568723,15217086759968104371,2302234369636642289,16074523479929488118,3311345152444723778,17744991579895373652,16110552311308186669,7146648708948556354,4818830453638906591,373235006830816765,18248345094381035405,16092819370863965485,17893609857692333650,18145279764235214592,5971497257084666591,14208288732781817328,18398013603173978847,17316078614011182032,4818799861474199085,3904042958472949234,17753998242279088863,18393509136582014509,4818799912745428269,17898113669761543667,16111115257235072285,3313632138811538018,16586193086936202454,16070864357514240735,17542328857929171314,16097885925276600109,17635833713434089330,10821585552090826541,18190847822746251999,16138418360577677101,3313860834579312770,5971492667432759718,16084656588754724856,3310645191610856242,17308141907741511496,2284501459307295533,9430300080153231609,10965693908695657974,18330459406900024031,10749513039638131757,3310849142804726495,6655437977842687811,3313385848388092639,3665669709821206485,11830391290625994232,18186344278953710047,9430476244367963693,661465657860697597,17551336065773703903,16093945317747018029,3312559014439417490,10583381256472551321,10583448113901022716,1145586262568676862,16138079248956599807,3310887755171360930,11736198307375144762,16103233991109586422,3312858079739902114,17567819810954219434,16130255578468432429,3310342401162084002,17560343414358335259,12889120911486044973,16874413458710015478,12190667578500315183,3311324102705390303,12889191280305954651,15793557313446161914,18425035226707481311,14041955554699698017,5489311539127922161,17853077528570610399,11736357831068278625,11253924559730650610,18213365842357961439,16139825736803408941,3310659056534681682,15194948527530893101,7867218258419199477,18001696458007892703,39725]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_6 : List (List Nat) := [[w6,w299,w8,w0,w4,w1,w2],[w6,w8,w69,w0,w4,w1,w2],[w6,w8,w0,w4,w36,w1,w2],[w300,w6,w8,w0,w4,w1,w2],[w104,w6,w8,w0,w4,w1,w2],[w6,w8,w301,w0,w4,w1,w2],[w6,w8,w0,w4,w1,w24,w2],[w65,w6,w8,w0,w4,w1,w2],[w76,w6,w8,w0,w4,w1,w2],[w6,w8,w302,w0,w4,w1,w2],[w6,w8,w0,w4,w1,w2,w11],[w6,w8,w0,w4,w1,w11],[w303,w6,w8,w0,w4,w1,w2],[w21,w6,w8,w0,w4,w1,w2],[w21,w6,w8,w0,w4,w1],[w6,w8,w0,w89,w4,w1,w2],[w6,w8,w0,w4,w1,w9,w2],[w6,w8,w0,w1,w9,w2],[w29,w6,w8,w0,w4,w1,w2],[w29,w6,w8,w0,w1,w2],[w154,w6,w8,w0,w4,w1,w2],[w6,w8,w0,w117,w4,w1,w2],[w6,w8,w0,w4,w1,w2,w155],[w304,w6,w8,w0,w4,w1,w2],[w176,w6,w8,w0,w4,w1,w2],[w6,w8,w0,w4,w33,w1,w2],[w6,w8,w0,w4,w1,w2,w14],[w31,w6,w8,w0,w4,w1,w2],[w54,w6,w8,w0,w4,w1,w2],[w296,w6,w0,w4,w1,w2,w5],[w6,w0,w84,w4,w1,w2,w5],[w166,w6,w0,w4,w1,w2,w5],[w6,w151,w0,w4,w1,w2,w5],[w194,w6,w0,w4,w1,w2,w5],[w6,w0,w4,w37,w1,w2,w5],[w6,w0,w37,w1,w2,w5],[w297,w6,w0,w4,w1,w2,w5],[w6,w30,w0,w4,w1,w2,w5],[w6,w30,w0,w1,w2,w5],[w195,w6,w0,w4,w1,w2,w5],[w6,w0,w4,w1,w16,w2,w5],[w6,w0,w4,w16,w2,w5],[w164,w6,w0,w4,w1,w2,w5],[w6,w18,w0,w4,w1,w2,w5],[w6,w18,w0,w4,w2,w5],[w298,w6,w0,w4,w1,w2,w5],[w6,w0,w4,w1,w2,w192,w5],[w193,w6,w0,w4,w1,w2,w5],[w6,w299,w0,w4,w1,w2,w5],[w6,w69,w0,w4,w1,w2,w5],[w6,w0,w4,w36,w1,w2,w5],[w300,w6,w0,w4,w1,w2,w5],[w104,w6,w0,w4,w1,w2,w5],[w6,w301,w0,w4,w1,w2,w5],[w6,w0,w4,w1,w24,w2,w5],[w65,w6,w0,w4,w1,w2,w5],[w76,w6,w0,w4,w1,w2,w5],[w6,w302,w0,w4,w1,w2,w5],[w6,w0,w4,w1,w2,w11,w5],[w6,w0,w4,w1,w11,w5],[w303,w6,w0,w4,w1,w2,w5],[w21,w6,w0,w4,w1,w2,w5],[w21,w6,w0,w4,w1,w5],[w6,w196,w0,w4,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_6 : LevelN true s27_T 6 s27_d_6_6 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 290 [18217869446280303327,16140107212048555309,3310958123982647522,16347888723853238078,11398039885240479222,18222373050202645215,16140388687293701677,3311941087394656498,13929439231265136431,4192285635404967410,14898716443598238431,3311239598690923202,17500818887281926062,9164252339758902770,17500758551378326239,3311450706245251778,17500983951411568427,6411985535655423481,11736218098619047740,18150314824768105973,6746161301189238573,18298934248162980575,4352995928901151277,17794530802134397663,18387633172703325997,17439027442960303071,16091429586841055293,4465323288733545987,279135482154311568,16158351700763098620,17371473384126219231,1431917348621590845,1431970125399948532,10465793873309674999,4465903831426661743,4466466782986571697,2585049959691968465,16078481782392110576,4773245043836646179,4467112755949020127,2584927913784893329,4392693143064165881,18312726603894629343,16074259596887192125,4464250164361425459,17808322908489269075,16105784824343520061,4465903832517180947,7058863977051471746,18101057219544560607,16132806447877571389,16090226974529552179,4463423332422646307,4890702753212653348,9529044257468595701,4465340880701487151,2584857545074270129,11834889465714393851,18249676148981842911,16070319011906184253,4464003873521922387,6043660541737819973,10754025619563298295,18182122090146714591,16133369398367847725,4463458515234455379,7196547961451700006,9673159582983536117,18114568031311586271,16133650873613010493,1674775488779648867,17614667995931636703,1432000636955612989,17599496920013946364,16081277260085490655,4465710316121878883,17902898372084199382,16120421537091131197,4467135285624175731,17542610401893634039,1431889860834352916,377733044461846013,9502357985356570847,6063944908275]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_7 : List (List Nat) := [[w6,w0,w4,w1,w2,w5,w56],[w132,w6,w0,w4,w1,w2,w5],[w110,w6,w0,w4,w1,w2,w5],[w6,w0,w89,w4,w1,w2,w5],[w6,w0,w4,w1,w9,w2,w5],[w6,w0,w1,w9,w2,w5],[w29,w6,w0,w4,w1,w2,w5],[w29,w6,w0,w1,w2,w5],[w154,w6,w0,w4,w1,w2,w5],[w6,w0,w117,w4,w1,w2,w5],[w6,w0,w4,w1,w2,w155,w5],[w304,w6,w0,w4,w1,w2,w5],[w176,w6,w0,w4,w1,w2,w5],[w6,w0,w167,w4,w1,w2,w5],[w6,w0,w4,w1,w2,w5,w101],[w294,w6,w0,w4,w1,w2,w5],[w102,w6,w0,w4,w1,w2,w5],[w6,w0,w4,w33,w1,w2,w5],[w6,w0,w4,w1,w2,w14,w5],[w31,w6,w0,w4,w1,w2,w5],[w54,w6,w0,w4,w1,w2,w5],[w6,w0,w4,w197,w1,w2,w5],[w6,w0,w4,w1,w2,w5,w13],[w73,w6,w0,w4,w1,w2,w5],[w41,w6,w0,w4,w1,w2,w5],[w6,w0,w4,w1,w28,w2,w5],[w6,w0,w4,w1,w28,w5],[w6,w0,w4,w1,w2,w5,w191],[w295,w6,w0,w4,w1,w2,w5],[w12,w6,w0,w4,w1,w2,w5],[w12,w6,w0,w4,w1,w5],[w107,w8,w0,w4,w1,w2,w5],[w8,w4,w1,w24,w11,w5],[w8,w0,w24,w9,w2,w5],[w8,w0,w4,w1,w370,w2,w5],[w74,w8,w0,w4,w1,w2,w5],[w8,w4,w1,w11,w5,w56],[w8,w0,w1,w9,w11,w5],[w8,w0,w4,w1,w11,w5,w13],[w41,w8,w0,w4,w1,w11,w5],[w8,w0,w4,w1,w27,w5],[w66,w8,w0,w4,w1,w2,w5],[w66,w0,w4,w1,w2,w5],[w133,w8,w0,w1,w2,w5],[w39,w8,w0,w4,w1,w2,w5],[w39,w0,w4,w1,w2,w5],[w8,w0,w4,w9,w2,w5,w13],[w8,w0,w4,w1,w51,w2,w5],[w40,w8,w0,w4,w1,w2,w5],[w12,w8,w0,w4,w1,w9,w5],[w77,w0,w1,w9,w2,w5],[w39,w8,w0,w1,w9,w2,w5],[w39,w0,w1,w9,w2,w5],[w21,w8,w0,w1,w9,w5],[w8,w0,w9,w2,w5,w13],[w8,w0,w1,w51,w9,w2,w5],[w40,w8,w0,w1,w9,w2,w5],[w8,w0,w1,w9,w28,w5],[w12,w8,w0,w1,w9,w5],[w12,w29,w8,w0,w1,w5],[w79,w8,w0,w4,w1,w2,w5],[w79,w0,w4,w1,w2,w5],[w134,w8,w4,w1,w2,w5],[w371,w8,w0,w4,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_7 : LevelN true s27_T 6 s27_d_6_7 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 481 [9502428354145673148,4467229448626257399,9502480031243558824,16125206594986655216,4465094592328236419,10655482899777970036,17564797844871265776,16115917894514091581,4124732676083610243,17767790529291260895,16128021349114308669,9529045288260009603,16084674219343821917,12195173363089275027,14813429654773011423,738026924540509683,11808203193644590047,7655545025774370291,17988467121486013407,4124732915602926141,4466796611996787679,12961090613505417194,5277642292216937969,17776797737135944671,16128302801005511229,4465235327466336595,9502502021445705611,7727605849628687856,16128780116325420383,4467416760131122867,17524595844471148395,16094951315337110333,4466642703374743187,3314313754377710811,16950970446963269550,6695987041360686843,17009038061115272284,1139689654708927260,13744628050899643901,1079715186967818703,17420420196664622108,71691198429709837,1075265463643266908,14106364229807919839,18153161253953748478,16135303365371161662,14251023944857339331,1088825472953600974,4464741645670994173,13902540254467652519,7799655041945685937,10105498979176222236,4463567250275494940,5899464946632944796,16121828906267065844,4466660296869411922,16094998919091838940,16135372776905494467,17853359552754218435,4463609204528913725,14899248833768460604,1147322915619683838,13223658354681954752,3138212803681111999,17932506681461998559,6718799812078026045,14107477314136101855,4389822430173806067,18162836981551846367,3326908046988242237,1067628899574098829,15267076695886991245,4466959362531606011,16116680810829176813,12818334216688414947,17432606835050672818,4485007864452955453,16419946386676835295,14528469727435534790,9502488758643052785,15266952659059470258,4124727036787703291,18150596862690321375,4463596958633651261,17167145376904634318,16073133764357643741,16081206289798918643,16420101410659368835,16076968023520394748,4463566133558902227,10655435551897018349,2237757191516971461,15932641391297020357,5899464947185556508,3312085127143488988,2296209148302581702,1098315238326751733,3314039230440463837,17433713286831136758,18234813142911619056,10191432608330517968,16135531664925783007,1147568106931876722,578496]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_8 : List (List Nat) := [[w12,w8,w0,w4,w1,w5,w101],[w8,w0,w4,w1,w372,w2,w5],[w12,w102,w8,w0,w4,w1,w5],[w34,w8,w0,w4,w1,w2,w5],[w34,w0,w4,w1,w2,w5,w13],[w34,w0,w4,w1,w2,w5],[w21,w8,w0,w4,w1,w5,w13],[w41,w8,w0,w4,w2,w5,w13],[w8,w0,w4,w1,w28,w5,w13],[w12,w8,w0,w4,w1,w5,w13],[w12,w8,w0,w4,w1,w13],[w8,w0,w4,w1,w85,w5,w13],[w78,w8,w0,w4,w1,w5,w13],[w41,w21,w8,w0,w4,w1,w5],[w41,w8,w0,w4,w1,w28,w5],[w12,w41,w8,w0,w4,w1,w5],[w12,w41,w8,w0,w4,w1],[w8,w0,w105,w4,w1,w5],[w107,w8,w3,w4,w1,w11,w7],[w107,w8,w3,w0,w9,w2,w7],[w47,w8,w3,w4,w1,w11,w7],[w47,w8,w3,w0,w9,w2,w7],[w8,w3,w24,w9,w11,w7],[w99,w3,w0,w1,w2,w7,w5],[w3,w0,w50,w1,w28,w7,w5],[w12,w3,w0,w50,w1,w7,w5],[w3,w0,w25,w9,w2,w7,w5],[w29,w3,w0,w25,w2,w7,w5],[w3,w0,w4,w25,w11,w7,w5],[w21,w3,w0,w4,w25,w7,w5],[w3,w0,w25,w52,w2,w7,w5],[w111,w3,w0,w32,w2,w7,w5],[w3,w0,w4,w25,w28,w7,w5],[w12,w3,w0,w4,w25,w7,w5],[w10,w35,w0,w4,w1,w11,w5],[w10,w21,w35,w0,w4,w1,w5],[w10,w35,w0,w1,w9,w2,w5],[w10,w29,w35,w0,w1,w2,w5],[w10,w35,w0,w4,w1,w28,w5],[w10,w12,w35,w0,w4,w1,w5],[w10,w3,w0,w4,w1,w27,w7],[w23,w3,w0,w1,w2,w7,w5],[w114,w3,w0,w1,w2,w7,w5],[w10,w3,w4,w1,w24,w11,w5],[w10,w3,w0,w24,w9,w2,w5],[w10,w3,w4,w1,w11,w5,w56],[w10,w3,w0,w1,w9,w11,w5],[w10,w3,w0,w4,w1,w27,w5],[w10,w133,w3,w0,w1,w2,w5],[w23,w0,w4,w1,w2,w7,w5],[w10,w48,w0,w4,w1,w2,w5],[w23,w0,w1,w9,w2,w7,w5],[w23,w0,w1,w2,w7,w5],[w10,w48,w0,w1,w9,w2,w5],[w10,w21,w3,w0,w1,w9,w5],[w10,w3,w0,w9,w2,w5,w13],[w10,w3,w0,w1,w9,w28,w5],[w10,w12,w3,w0,w1,w9,w5],[w10,w12,w29,w3,w0,w1,w5],[w10,w134,w3,w4,w1,w2,w5],[w10,w12,w3,w0,w4,w1,w13],[w10,w12,w41,w3,w0,w4,w1],[w10,w3,w0,w105,w4,w1,w5],[w3,w0,w4,w1,w2,w189,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_8 : LevelN true s27_T 6 s27_d_6_8 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 292 [10160398659019994399,7058863645823634748,12555457002420691935,18227158129370133471,16140687754741669693,5618455897981452082,16419860693472501504,4633626793882963451,17727539569235784671,16068929218395533389,16104958007705540835,15987466276550079748,18293590759935177165,4465160551044776013,16131204737670569887,17572905343265919219,71444014466878972,16082140955290852573,14412890850999532292,16509616713227158981,1071246611173606623,13829688844690883295,12961133098351054540,351240355205631484,3449843025518228477,11224656943170858491,8282732163643384002,6769123208857071496,17784553841187565425,1576196092333125213,868315453532917703,5616074439244200797,17561239324018669839,16071010341843852576,6980407958533812244,17371755107714462390,16080085362121897485,1661260979916304916,16122180734692028751,6863853057443689236,1503925141957115069,17356265893192719024,215978378930368845,16090161639221944157,7011531763486733844,18100517549756629948,14668776030830913503,3138324279294145311,16072680001280480479,17804101110792772372,995662720523026765,2657107622449438477,17929697489721642480,16135119728740609661,2027268536656398055,16131104750778771423,12805175347694909927,14901797797842640207,57511390010990365]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_9 : List (List Nat) := [[w47,w3,w4,w1,w11,w7,w5],[w47,w3,w0,w9,w2,w7,w5],[w3,w24,w9,w11,w7,w5],[w74,w3,w4,w1,w11,w7,w5],[w3,w4,w1,w24,w27,w7,w5],[w3,w4,w1,w24,w27,w7],[w74,w3,w0,w9,w2,w7,w5],[w3,w4,w1,w27,w7,w5,w56],[w3,w4,w1,w27,w7,w56],[w3,w0,w9,w11,w7,w5,w13],[w3,w0,w1,w9,w27,w7,w5],[w3,w0,w1,w9,w27,w7],[w3,w0,w4,w1,w27,w7,w13],[w3,w0,w4,w1,w349,w7,w5],[w41,w3,w0,w4,w1,w27,w7],[w373,w3,w0,w4,w1,w27,w5],[w373,w3,w0,w4,w1,w27,w7],[w3,w0,w4,w1,w27,w351,w7],[w477,w3,w0,w4,w1,w27,w7],[w374,w3,w0,w4,w1,w2,w5],[w22,w0,w4,w2,w7,w5,w13],[w12,w22,w0,w4,w1,w7,w5],[w3,w0,w4,w1,w2,w109,w5],[w15,w55,w0,w4,w1,w2,w5],[w15,w49,w0,w4,w1,w2,w5],[w15,w12,w3,w0,w4,w1,w5],[w3,w0,w4,w51,w2,w7,w13],[w12,w3,w0,w4,w9,w7,w13],[w12,w3,w0,w4,w1,w51,w7],[w40,w12,w3,w0,w4,w1,w7],[w40,w3,w0,w4,w1,w2,w109],[w40,w3,w0,w4,w1,w375,w7],[w15,w3,w0,w1,w68,w2,w5],[w15,w22,w3,w0,w1,w2,w5],[w40,w22,w3,w0,w1,w2,w7],[w22,w0,w135,w9,w2,w7,w5],[w374,w3,w0,w1,w9,w2,w5],[w22,w0,w9,w2,w7,w5,w13],[w15,w22,w0,w1,w2,w7,w5],[w15,w22,w0,w1,w2,w5],[w40,w22,w0,w1,w2,w7,w5],[w22,w0,w1,w9,w28,w7,w5],[w12,w22,w0,w1,w9,w7,w5],[w3,w0,w1,w9,w2,w109,w5],[w49,w0,w1,w9,w2,w7,w5],[w15,w3,w0,w1,w51,w2,w7],[w15,w55,w0,w1,w9,w2,w5],[w15,w49,w0,w1,w9,w2,w5],[w49,w0,w1,w9,w2,w5],[w15,w3,w0,w9,w2,w5,w13],[w15,w3,w0,w1,w51,w2,w5],[w15,w3,w0,w1,w9,w28,w5],[w15,w12,w3,w0,w1,w9,w5],[w17,w3,w0,w9,w2,w5,w13],[w21,w3,w0,w9,w7,w5,w13],[w3,w0,w51,w9,w2,w7,w13],[w40,w3,w0,w9,w2,w7,w13],[w3,w0,w9,w28,w7,w5,w13],[w12,w3,w0,w9,w7,w5,w13],[w12,w3,w0,w9,w7,w13],[w3,w0,w9,w85,w7,w5,w13],[w78,w3,w0,w9,w7,w5,w13],[w40,w3,w0,w1,w51,w2,w7],[w3,w0,w1,w51,w9,w28,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_9 : LevelN true s27_T 6 s27_d_6_9 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 424 [2656915070276921311,16080910052016410102,7425866935944738082,18066963823388516267,1504179452067045228,11307832757191540214,17485993176209533852,15568659875627172429,11695277744107465615,1504091343702174491,12961135585573895670,16092482029312167423,4261777212825268419,2657030338838519755,14685019898405108410,16708198821846066399,16076792915137788861,6646738278880585764,18383449532902520031,286746846006927137,14637255901723307979,5617892951145575455,8046756391587719949,13454825904026809782,18064424901889970938,13453042829001064274,14606633380811525626,13055842463946164920,2111619494875956218,12948927408617213867,16138915059351888380,2291167600064453059,14668786110785778610,12390051219097055775,2449029904396700477,2290928468935714015,3809939173127689138,2071976121415451378,3809864031579934605,1130260531564592626,14707573425441927607,1091261051180939231,17532246223726021361,17317270697108627367,4467561893248852813,3809925772727607229,17352603971265360826,17355207062240681948,7155643995398325069,17282340227724933087,16072842252668690177,17524877297005231924,16135621184776559933,15266987177980178756,3696875047742557695,2616011525269957436,18156225799099641867,951471124214948173,15058921008621489707,7227702653156678942,379674027942692063,5618756066835558991,17638986616110641300,16085578372327202596,15583826058129833780,10231820208394489332,18322014632107962433,1535150986666964045,412554068472947679,4962721384560138463,4465940113064705241,18366769123838975966,1872614341004492109,12573487088863492955,12806107733555209439,17444939117819703786,16073133713120014893,7029542529267528228,17512492784739053791,5616568663140181069,6115731673456041956,4309201523301995443,12706026196244296671,412295234705486001]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_10 : List (List Nat) := [[w12,w3,w0,w1,w51,w9,w7],[w3,w0,w51,w147,w9,w2,w7],[w40,w3,w0,w1,w9,w28,w7],[w40,w12,w3,w0,w1,w9,w7],[w40,w3,w0,w1,w9,w2,w109],[w40,w3,w0,w1,w9,w375,w7],[w40,w3,w0,w1,w9,w478,w7],[w17,w46,w0,w4,w1,w2,w5],[w17,w12,w3,w0,w4,w1,w13],[w17,w3,w0,w4,w1,w85,w5],[w17,w78,w3,w0,w4,w1,w5],[w12,w41,w3,w0,w4,w7,w13],[w10,w3,w0,w112,w58,w1,w2],[w3,w113,w50,w1,w11,w7],[w10,w3,w0,w112,w4,w32,w2],[w3,w113,w4,w25,w11,w7],[w3,w0,w113,w25,w52,w2,w7],[w6,w3,w0,w112,w4,w1,w2],[w10,w35,w3,w112,w4,w1,w11],[w6,w3,w0,w4,w58,w1,w2],[w6,w3,w0,w58,w1,w2],[w10,w35,w3,w0,w58,w1,w11],[w10,w21,w35,w3,w0,w58,w1],[w10,w35,w3,w0,w1,w130,w2],[w10,w99,w35,w0,w1,w2,w7],[w10,w3,w50,w1,w24,w11,w7],[w10,w99,w3,w0,w1,w11,w7],[w10,w99,w21,w3,w0,w1,w7],[w10,w479,w3,w0,w1,w2,w7],[w6,w87,w3,w0,w1,w2],[w10,w35,w3,w0,w1,w219,w2],[w10,w48,w0,w1,w149,w2,w7],[w6,w3,w0,w4,w1,w32,w2],[w10,w35,w3,w0,w32,w9,w2],[w10,w29,w35,w3,w0,w32,w2],[w355,w3,w0,w4,w32,w2,w7],[w10,w3,w4,w25,w24,w11,w7],[w10,w3,w0,w25,w9,w11,w7],[w23,w3,w0,w4,w32,w2,w7],[w10,w48,w0,w4,w25,w2,w7],[w23,w3,w0,w32,w9,w2,w7],[w23,w3,w0,w32,w2,w7],[w10,w48,w0,w25,w9,w2,w7],[w10,w21,w3,w0,w25,w9,w7],[w114,w3,w0,w25,w2,w7],[w6,w3,w0,w4,w32,w2],[w10,w3,w0,w4,w32,w2,w376],[w10,w35,w3,w0,w4,w32,w11],[w10,w21,w35,w3,w0,w4,w32],[w10,w35,w3,w0,w32,w130,w2],[w10,w111,w35,w3,w0,w32,w2],[w10,w3,w4,w25,w198,w11,w7],[w10,w3,w0,w198,w52,w2,w7],[w10,w3,w0,w480,w25,w2,w7],[w10,w377,w3,w0,w52,w2,w7],[w10,w3,w0,w25,w52,w11,w7],[w23,w3,w0,w32,w130,w2,w7],[w3,w0,w25,w52,w2,w481,w7],[w10,w48,w0,w25,w52,w2,w7],[w10,w21,w3,w0,w25,w52,w7],[w10,w3,w0,w52,w2,w7,w13],[w10,w17,w3,w0,w52,w2,w7],[w10,w3,w0,w293,w25,w2,w7],[w10,w3,w0,w32,w9,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_10 : LevelN true s27_T 6 s27_d_6_10 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 261 [17643068914145539855,17415621034550973773,17750057340785888368,16451084074476691411,1149629529562532956,351241923044703680,17492384664743398904,17946681150011015821,8063429046055301008,3205290802239373009,4574314971617372383,1006475069748497912,16119876143193317351,17679255131210513236,18254461228149596144,16070618079354152269,5618333855746226472,7268707054106501109,8133345814936447857,18378943797828657294,16088632426592425461,5618069970824852836,16086879369395756934,5616099647330056804,7268602600669634406,7268649703128321533,13751522517723409199,7400957367605549831,4679468760118804720,937891118588419853,17352601428672214239,8421680713284048461,10632418234137529840,1035018685071093851,5617499807451330783,5617167003580423991,8421581004937158487,7443879902032907768,18258964068640978143,10230215443354715981,5617150778099949427,17358858621913460903,9479498916872274445,5616221896223388895,16114879964658922007,6874170951213198308,17530506771217670384,224]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_11 : List (List Nat) := [[w10,w29,w3,w0,w32,w2,w7],[w10,w3,w0,w4,w32,w11,w7],[w10,w21,w3,w0,w4,w32,w7],[w10,w3,w0,w32,w130,w2,w7],[w10,w111,w3,w0,w32,w2,w7],[w10,w3,w0,w4,w32,w2,w368],[w6,w64,w3,w0,w4,w2],[w10,w35,w64,w3,w0,w4,w11],[w10,w21,w35,w64,w3,w0,w4],[w10,w23,w3,w0,w1,w2,w7],[w10,w354,w3,w0,w1,w2,w7],[w6,w358,w3,w0,w4,w1,w2],[w6,w87,w3,w0,w4,w1,w2],[w6,w64,w3,w0,w4,w1,w2],[w6,w3,w0,w4,w1,w2,w376],[w6,w482,w3,w0,w4,w1,w2],[w10,w6,w0,w37,w1,w2,w7],[w10,w6,w30,w0,w1,w2,w7],[w10,w6,w0,w4,w16,w2,w7],[w10,w6,w18,w0,w4,w2,w7],[w10,w6,w0,w4,w1,w11,w7],[w10,w21,w6,w0,w4,w1,w7],[w10,w6,w0,w1,w9,w2,w7],[w10,w29,w6,w0,w1,w2,w7],[w10,w35,w3,w4,w1,w24,w11],[w10,w35,w3,w0,w24,w9,w2],[w10,w35,w3,w0,w1,w9,w11],[w10,w23,w0,w4,w1,w2,w7],[w10,w23,w0,w1,w9,w2,w7],[w10,w23,w0,w1,w2,w7],[w10,w35,w23,w3,w0,w1,w2],[w10,w21,w35,w3,w0,w1,w9],[w10,w114,w35,w0,w1,w2,w7],[w10,w3,w4,w1,w199,w11,w7],[w10,w3,w0,w199,w9,w2,w7],[w10,w200,w3,w4,w1,w11,w7],[w10,w200,w3,w0,w9,w2,w7],[w10,w3,w24,w9,w11,w7],[w10,w47,w3,w4,w1,w11,w7],[w10,w3,w0,w24,w59,w2,w7],[w23,w3,w0,w24,w2,w7],[w10,w47,w3,w0,w9,w2,w7],[w10,w75,w0,w4,w1,w2,w7],[w10,w3,w0,w1,w59,w11,w7],[w23,w3,w0,w1,w11,w7],[w10,w287,w0,w4,w1,w2,w7],[w10,w55,w0,w4,w1,w2,w7],[w10,w48,w0,w1,w59,w2,w7],[w10,w21,w3,w0,w1,w59,w7],[w22,w23,w3,w0,w1,w2,w7],[w15,w3,w0,w1,w59,w2,w7],[w15,w23,w3,w0,w1,w2,w7],[w23,w3,w55,w0,w1,w2,w7],[w40,w23,w3,w0,w1,w2,w7],[w21,w23,w3,w0,w1,w7],[w10,w15,w22,w0,w1,w2,w7],[w10,w287,w0,w1,w9,w2,w7],[w10,w48,w0,w1,w68,w2,w7],[w10,w55,w0,w1,w9,w2,w7],[w10,w114,w3,w0,w52,w2,w7],[w359,w3,w75,w0,w4,w2,w7],[w3,w75,w4,w1,w11,w7],[w3,w75,w0,w9,w2,w7],[w47,w3,w9,w11,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_11 : LevelN true s27_T 6 s27_d_6_11 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 384 [7713310953207264479,805863320115162880,16071364963599417567,4826186697579433588,9574380463904317269,5210088095950867953,2157522499707045087,5620069233358855991,16074458663239343960,16137679454706017352,5616649402640627844,4098038226466693048,16084621455328054779,15586392540806249528,17316586525218318559,18170018242288295810,6403892780569255747,15244120864730549744,10229690017190201567,18406146316221079299,16105591293737902989,670472865695987288,17607068155723524319,206911930546446184,3543754103520071161,17623956541583087839,16138734968151951693,15047393729483504740,8740909173013302768,16072517528524657887,5616856110243643012,10727300044225175510,2826254055823871472,5617432253079047667,2362864642434403481,3444232995793496287,17144397398302960251,13071944130820438152,8907101150527992247,14265072375129871583,13355669994742355167,2556773455428565433,16134512900141191330,16140195145047733280,7556989545909124244,1117159428805709304,17874744374822142195,5616598660650180480,10727549358395678474,10231848641079430655,5616243682528255875,8520659036485980105,17626949291186778159,17874568453094170370,18396938950004760322,17929076613190258641,17503203982378478157,17719377021787677581,6988294555291553600,17586289651821359999,1101778755695649101,17556403490491678963,4572912294913069853,5619670861561573238,347332903584665481,10172028450396507468,10229820678567412928,2712538230824111542,6345008464909991410,17671884852873556599,6048939739072050003,16131469394175147810,2468239202907234724,16077330209322562218,17431778451591669412,16134512859607457869,68865006412392]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_12 : List (List Nat) := [[w138,w55,w0,w4,w1,w2,w7],[w288,w3,w55,w0,w4,w2,w7],[w40,w49,w0,w4,w1,w2,w7],[w3,w0,w135,w9,w2,w7,w88],[w108,w3,w0,w483,w9,w2,w7],[w168,w22,w3,w0,w9,w2,w7],[w15,w22,w3,w0,w135,w2,w7],[w22,w3,w0,w1,w2,w7,w109],[w15,w108,w3,w0,w1,w2,w7],[w15,w22,w3,w0,w1,w2,w88],[w3,w0,w9,w201,w484,w2,w7],[w15,w122,w22,w3,w0,w1,w2],[w15,w22,w55,w0,w1,w2,w7],[w22,w3,w55,w0,w1,w2,w7],[w15,w22,w49,w0,w1,w2,w7],[w138,w55,w0,w1,w9,w2,w7],[w288,w3,w55,w0,w9,w2,w7],[w40,w49,w0,w1,w9,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_12 : LevelN true s27_T 6 s27_d_6_12 := levelStep_fast (nl := 968) (nx := s27_x_5) (decHints s27_P 63 [11118816442054124767,9160888230577758048,17465600979896950563,1104312076834150989,17350766253301511412,5005996623825757005,15337657192191753903,5483408132360314352,18204920805334683120,4637850858787185693,16099076603883944815,2817134556324]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := (((s27_d_6_0 ++ (s27_d_6_1 ++ s27_d_6_2)) ++ (s27_d_6_3 ++ (s27_d_6_4 ++ s27_d_6_5))) ++ ((s27_d_6_6 ++ (s27_d_6_7 ++ s27_d_6_8)) ++ ((s27_d_6_9 ++ s27_d_6_10) ++ (s27_d_6_11 ++ s27_d_6_12))))
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append (LevelN_append s27_l_6_0 (LevelN_append s27_l_6_1 s27_l_6_2)) (LevelN_append s27_l_6_3 (LevelN_append s27_l_6_4 s27_l_6_5))) (LevelN_append (LevelN_append s27_l_6_6 (LevelN_append s27_l_6_7 s27_l_6_8)) (LevelN_append (LevelN_append s27_l_6_9 s27_l_6_10) (LevelN_append s27_l_6_11 s27_l_6_12))))
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 786 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : List (List Nat) := [[w8,w3,w0,w4,w1,w2,w5,w60],[w8,w0,w53,w4,w1,w2,w5],[w8,w3,w53,w4,w1,w11,w7],[w97,w8,w3,w0,w1,w2,w7],[w67,w8,w3,w0,w4,w1,w2,w7],[w10,w3,w0,w4,w1,w2,w5,w60],[w3,w53,w4,w1,w11,w7,w5],[w97,w3,w0,w1,w2,w7,w5],[w378,w0,w4,w1,w2,w7,w5],[w67,w3,w0,w4,w1,w2,w7,w5],[w67,w3,w0,w4,w1,w2,w5],[w3,w0,w53,w4,w25,w2,w7],[w10,w35,w3,w0,w4,w1,w2,w60],[w10,w3,w53,w4,w1,w11,w7],[w10,w97,w3,w0,w1,w2,w7],[w10,w3,w0,w50,w1,w2,w7,w60],[w10,w3,w0,w4,w25,w2,w7,w60],[w3,w0,w53,w4,w32,w2,w7],[w10,w86,w3,w0,w4,w1,w2,w7],[w10,w86,w0,w4,w1,w2,w7],[w10,w3,w4,w1,w11,w7,w60],[w10,w289,w3,w0,w1,w2,w7],[w67,w3,w4,w1,w11,w7],[w10,w3,w290,w0,w4,w1,w2,w7],[w3,w485,w0,w4,w1,w2,w7,w5],[w10,w204,w3,w0,w4,w1,w2,w5],[w10,w361,w3,w0,w4,w1,w2,w7],[w10,w204,w3,w0,w50,w1,w2,w7],[w10,w204,w3,w0,w4,w25,w2,w7],[w174,w3,w0,w4,w32,w2,w7],[w8,w3,w0,w4,w1,w2,w5,w136],[w8,w0,w4,w116,w1,w2,w5],[w169,w8,w3,w0,w4,w1,w2,w7],[w137,w8,w3,w0,w4,w1,w2,w7],[w10,w3,w0,w4,w1,w2,w5,w136],[w169,w3,w0,w4,w1,w2,w7,w5],[w291,w0,w4,w1,w2,w7,w5],[w137,w3,w0,w4,w1,w2,w7,w5],[w137,w3,w0,w4,w1,w2,w5],[w12,w3,w0,w4,w116,w1,w7,w5],[w10,w35,w3,w0,w4,w1,w2,w136],[w10,w169,w3,w0,w4,w1,w2,w7],[w10,w3,w0,w4,w25,w2,w7,w136],[w10,w3,w0,w4,w115,w2,w7,w136],[w10,w170,w3,w0,w4,w1,w2,w7],[w10,w170,w0,w4,w1,w2,w7],[w10,w486,w3,w0,w4,w1,w2,w7],[w3,w0,w4,w1,w379,w2,w7,w5],[w10,w3,w0,w4,w1,w487,w2,w7],[w10,w3,w380,w0,w4,w1,w2,w7],[w3,w0,w4,w488,w2,w7],[w3,w0,w489,w4,w1,w2,w7,w5],[w10,w205,w3,w0,w4,w1,w2,w5],[w12,w45,w3,w0,w4,w1,w7,w5],[w10,w292,w3,w0,w4,w1,w2,w7],[w10,w205,w3,w0,w4,w25,w2,w7],[w10,w205,w3,w0,w4,w115,w2,w7],[w206,w3,w0,w4,w2,w7,w26],[w17,w61,w3,w0,w4,w2,w7],[w8,w3,w0,w4,w1,w2,w5,w26],[w8,w0,w4,w1,w19,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 786) (nx := s27_x_6) (decHints s27_P 1079 [13997098847474293295,1395868696530861555,18152900400385018817,12954463573143927868,6183106687397908174,3170814305663040700,10378959337956387869,14400207578158871308,9205144276212699087,13893535310350041798,18162019974826143984,13343897468554972412,139645918131991417,8643955328997626611,8354542333690313007,17960099972602197583,13598557235671019315,5616769937256084172,14631803901933813536,14662818364627078044,8956313595877390415,10986668428366623563,14644245441377251472,12080813277112515763,351160887649237295,8320903625981260787,140458159976255635,1521681416352560399,13455263863729030367,7274636185787519228,1161703430762333407,4597070421104590639,13597598503828213239,1138192085178118908,79099824549400853,3316532150253682555,9509269383474281275,2058124173249544315,14398795279953493391,10914958066910222290,15218746811340025900,16340136771152495299,4439208990654615024,11212691062788042107,14496881233058444349,10930353982825509759,8907155735439220537,8042192984376684411,5400239363846485889,12794844222284477871,7129884047605436439,18099696487470075648,17560344647349559314,370134300084613042,4546719509792223424,9172410981996775161,15263012194094920689,15298582228439493363,14121449616490999671,15218746811333299696,12813641703151645683,15632908296914195636,13163807610775000143,13237156730470250935,15121639302176945111,10439193971734441841,12712261174653321152,11309087328953121175,351265311483198331,5412514881327402492,4510261188878093085,17820530634613761763,1503992603590549380,2175777647989791398,11330968515594039785,1138085885775051477,8927253557410483029,13708718362406166445,12894851233980877062,405595635481557519,13974937673031092751,9159529023474556691,14470365699552295881,6695580480323507139,2257363090662289423,12619156994400581877,7417726887613479895,801759572717387957,16234697241444252402,4345124800009466193,7787189901933694028,3450124510362812689,18243823537998378189,18212913260201251174,17640565990306565330,16090311241669495884,5580240930306913936,8139366886156543199,4639290198775394125,102195236659114496,1404861469630323953,1524100409324540383,14686820985726485295,17370911377810474058,14906581696977325141,288547837639078650,2314928019345300256,13983784596279636064,16002739417345908154,144680475062066706,2314850345941073952,2178438207453732896,18281448656992923989,10091278513402234637,5816134270396698847,16073740644008291500,5780355166419465233,7389006648828438197,586839085759354112,2163617196149354576,3405560792768241803,2211725887871250436,2169362353642677471,18359995680649322015,13654891839370682229,18352477254397972158,13741990997088230631,4160737118]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w8,w3,w0,w4,w1,w19,w11,w7],[w8,w3,w0,w4,w19,w9,w2,w7],[w8,w3,w0,w19,w9,w2,w7],[w8,w3,w0,w4,w1,w2,w7,w13],[w17,w8,w3,w0,w4,w1,w2,w7],[w10,w3,w0,w4,w1,w2,w5,w26],[w3,w0,w4,w1,w19,w11,w7,w5],[w3,w0,w4,w19,w9,w2,w7,w5],[w3,w0,w19,w9,w2,w7,w5],[w61,w3,w0,w4,w2,w7,w5,w26],[w41,w3,w0,w4,w19,w2,w7,w5],[w63,w0,w4,w1,w2,w7,w5,w26],[w63,w0,w4,w1,w2,w7,w5],[w17,w3,w0,w4,w1,w19,w2,w5],[w17,w3,w0,w4,w1,w2,w7,w5],[w17,w3,w0,w4,w1,w2,w5],[w12,w3,w0,w4,w1,w19,w7,w5],[w10,w35,w3,w0,w4,w1,w2,w26],[w10,w3,w0,w4,w1,w19,w11,w7],[w10,w3,w0,w4,w19,w9,w2,w7],[w10,w3,w0,w19,w9,w2,w7],[w10,w100,w3,w0,w4,w19,w2,w7],[w10,w3,w0,w4,w1,w2,w7,w13],[w10,w3,w0,w50,w1,w2,w7,w26],[w10,w3,w0,w171,w1,w2,w7,w26],[w10,w3,w0,w4,w25,w2,w7,w26],[w10,w63,w0,w4,w1,w2,w7,w26],[w10,w46,w3,w0,w4,w1,w2,w7],[w10,w46,w0,w4,w1,w2,w7,w26],[w10,w46,w0,w4,w1,w2,w7],[w10,w3,w0,w4,w1,w11,w7,w26],[w10,w3,w0,w4,w9,w2,w7,w26],[w10,w3,w0,w9,w2,w7,w26],[w3,w0,w19,w9,w11,w7],[w63,w3,w0,w4,w1,w11,w7],[w17,w3,w0,w4,w1,w11,w7],[w17,w3,w0,w4,w9,w2,w7],[w22,w3,w0,w4,w2,w7,w26],[w22,w3,w0,w19,w9,w2,w7],[w22,w0,w19,w9,w2,w7],[w15,w3,w0,w9,w2,w7,w26],[w15,w3,w0,w9,w2,w26],[w63,w3,w0,w9,w2,w7,w26],[w3,w0,w9,w2,w7,w13],[w17,w3,w0,w19,w9,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 786) (nx := s27_x_6) (decHints s27_P 1018 [9010706631464344361,7910556358836095567,13310585178837004977,3124120570828223010,5616748303799600927,18096834581444108131,9654115664384437207,12317550769810140525,15839562515550396395,7289630631274777366,8498610231543525819,3809770103233936587,1278088833234877182,17727187457952631935,13482470107592467533,2656889946257006523,16100927446838925307,2608111490178923572,12662842655483808041,7761403860163193341,17488354747515948528,1971401387534369565,8210828144197704539,1585748317048905973,5876981713099286518,16217093179238994143,3755422162430587218,6061269237261934315,13474774688676073745,3809912200917075137,17559688857239120379,10343063106491642144,16284102558914426610,16121474020639044655,17158633208355092801,6565116042644549632,16075864671184945023,17559284039877916500,2493940720104578841,2450731279542147840,15182156682300957392,2500257361691842850,6568022805741251360,3137755201396218651,8897957611717178255,13308224704574386879,1111175275865769659,7715346794274424062,6985131878464221473,13024239826656882945,2048936557734270470,484892985823006726,11599600376800375280,1005920167238695535,5899704851684777733,18306851029869993460,5899685953677615014,7052589673474911231,17360831094044218866,12683743693113984269,837420205621965509,6890777946057809954,17883558353109343677,5619213462341288646,7762621752627911623,2161287357393797199,11461032259761409478,13402254389752562937,5757322098452029919,11004741467527560625,16262500590912122926,10913593176984888561,16551266333263243689,2169450938728717968,12826818956576092640,13019962807279419873,14826067333104502900,916779348113477837,12889350550444883968,9032914278006259907,9707310307368729419,8888833658420949128,12612243323809946844,2167905684246011,2164368959606639,483768282808482683,7740313393789143819,393184507420754672,7059023439670045550,11596774883352556064,224599587057847792,30150851058207247,1971172224938880544,5616748986941266715,16069602271492571752,16081028201171892100,8205284132244029572,4253514466418884647,195992288701131550,2306408158727430658,2314885437700664834,2159527828212457216,2995693225974751175,7359486186197725197,11499643573967564802,113961096261342453,16150642672319602720,18140255337305884657,2306467660440920025,2738230500437040112,136145937169842688,2306406157399678766,2657159101993320480,15398283994858652313,17806960887143200354,618364240111031069,13516975816983981406,12601197034436685903,16406625537332480512,11034617782137998849,540958759330052594,12683739302375101663,13249825734180929544,3165289200387]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w17,w3,w0,w9,w2,w7],[w22,w3,w0,w9,w2,w7,w26],[w15,w3,w0,w19,w9,w2,w7],[w17,w100,w3,w0,w4,w2,w7],[w17,w3,w0,w4,w1,w364,w2,w7],[w17,w3,w0,w293,w1,w2,w7],[w17,w3,w0,w363,w1,w2,w7],[w17,w3,w0,w4,w25,w2,w7],[w206,w3,w207,w0,w4,w1,w2,w7],[w10,w3,w207,w0,w4,w1,w2,w7],[w3,w207,w0,w4,w1,w11,w7],[w206,w3,w0,w4,w1,w11,w7],[w3,w0,w4,w365,w1,w2,w7,w5],[w10,w100,w3,w0,w4,w1,w2,w5],[w61,w3,w0,w4,w1,w11,w7,w5],[w61,w3,w0,w4,w2,w7,w5,w13],[w12,w61,w3,w0,w4,w1,w7,w5],[w10,w202,w3,w0,w4,w1,w2,w7],[w10,w100,w3,w0,w50,w1,w2,w7],[w10,w100,w3,w0,w171,w1,w2,w7],[w10,w100,w3,w0,w4,w25,w2,w7],[w10,w100,w3,w0,w4,w1,w11,w7],[w10,w8,w0,w4,w1,w24,w2,w7],[w10,w8,w0,w4,w1,w11,w7],[w10,w8,w0,w4,w1,w9,w2,w7],[w10,w8,w0,w1,w9,w2,w7],[w10,w29,w8,w0,w1,w2,w7],[w8,w0,w131,w4,w1,w2,w5],[w8,w3,w131,w4,w1,w11,w7],[w220,w8,w3,w0,w1,w2,w7],[w8,w0,w4,w203,w1,w2,w5],[w366,w8,w3,w0,w4,w1,w2,w7],[w8,w0,w4,w1,w43,w2,w5],[w8,w3,w0,w4,w1,w43,w11,w7],[w8,w3,w0,w4,w43,w9,w2,w7],[w8,w3,w0,w43,w9,w2,w7],[w3,w0,w4,w1,w43,w2,w7,w5],[w3,w0,w43,w9,w2,w7],[w6,w3,w0,w4,w1,w2,w7,w5],[w6,w3,w0,w4,w1,w2,w7],[w8,w3,w0,w4,w1,w11,w7,w5],[w8,w3,w0,w1,w9,w2,w7,w5],[w29,w8,w3,w0,w1,w2,w7,w5],[w41,w8,w3,w0,w4,w1,w2,w7],[w12,w8,w3,w0,w4,w1,w7,w5],[w6,w3,w0,w4,w1,w2,w5],[w6,w3,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 786) (nx := s27_x_6) (decHints s27_P 1058 [13437336796869856139,9358203496758636711,10439282492367298314,8871532379259335613,17296762523191472251,1090139070717228829,16108168563057619890,17795889129453386852,4286027926494639024,1117419435966006192,2995494227077631803,962392749678699743,5616798033920632031,3048358743567626314,16143801515518654367,3108079741000162806,2995504819175985631,2157236316213806207,16077329164880162825,8421666363489060721,1117419571301531150,13476337846975500767,12649204015744183142,13807761581406183935,9707149169313710088,12827923456099224320,11487281802951054547,12114102517412351480,17730631510589306544,17501058982325218656,17296293238050177120,16077289321231085664,10055148186847151761,12721294586516549121,2832196194991604195,5764760357971030496,12684025859549431478,5740870364249981275,5425433696549946612,15914783590556858503,12948658563000851371,230663567985810954,411921622605712203,6592105319107361566,13900276551625977212,7718615279741191410,10511226805724469168,12830592289088190647,2158825287284094924,5618820362790706057,17705412624715299605,7041819880323813178,14492015779889356277,2157904864605049275,6947867980668535481,13236593694553024939,14756003323455404996,16793343442305795298,14919006437634232108,17928624446162046200,13888697589734657798,823555464739544851,17491627669680934699,8714696939328711580,5716460604085434831,13176887437233549525,17676413292418758096,1535539453775273372,12759720148886207505,5340704884382419919,17076308644727623356,12812405261425827835,14898166802152342990,9042450886034378673,905435497572059723,17494188584405306419,13902544716494397252,15554042990681968576,13891997642802577607,10860071524685943536,3419350523170456051,3428072341962821113,16074403958744928201,15064804343477421729,8799462882419131336,1025795974230924523,492593449295749005,2211568397510898180,10370871766895292907,16999710899630504952,11664300020529401148,17361013450049910222,872323872439925277,2159424106164584640,7857920526758883371,7120982710985863857,2283874439162429483,17353128932728288187,17488004070893103898,15181371754622577948,4470701393459729666,3094766669829005318,53164273588768043,16408548996968090368,16265712255616991569,1231930071487214930,16072022378876572949,6967273896659929521,14297998488331071967,1870083934311534028,15339006433280640223,16073862599726653200,11021748733583758036,11742358621065793809,7790653143445778911,16076150131935631093,5891235030712541105,13600657516821183691,16104041844743360300,17708681204769802177,13335685219285185101,7790659041187698174,842650253124493149,10024444391394574678,16073651710875008015,2160252137418651841,17432675431008506300,5616530734388736407,5849698667713130766,17569069006217925087,16099557184544656669,12474404511242123217,18289645633792627167,16072817104706858269,2158316995108270561,16275848653298589518,16073656647327555063,2160568797069441505,16275989390921162702,3395135715238944255,17722191539577549279,16109127342879633181,2160586389272263153,18370710504394842575,16073397578948935453,3311274783633437186,207007450585554768,12695077814874942968,18303437920804799199,16073679054194077741,3311292375836258834,1359930054705078097,8]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_3 : List (List Nat) := [[w8,w3,w0,w4,w1,w24,w2,w5],[w8,w3,w0,w4,w1,w11,w5],[w8,w3,w0,w4,w1,w2,w5,w56],[w110,w8,w3,w0,w4,w1,w2,w5],[w8,w3,w0,w4,w1,w9,w2,w5],[w8,w3,w0,w1,w9,w2,w5],[w29,w8,w3,w0,w1,w2,w5],[w8,w3,w0,w4,w1,w2,w5,w101],[w102,w8,w3,w0,w4,w1,w2,w5],[w8,w3,w0,w4,w1,w2,w5,w13],[w41,w8,w3,w0,w4,w1,w2,w5],[w12,w8,w3,w0,w4,w1,w5],[w6,w8,w0,w4,w1,w2,w5],[w6,w8,w0,w4,w1,w2],[w6,w0,w4,w1,w2,w5],[w8,w0,w4,w1,w24,w2,w5],[w8,w0,w4,w1,w11,w5],[w8,w0,w4,w1,w2,w5,w56],[w110,w8,w0,w4,w1,w2,w5],[w8,w0,w4,w1,w9,w2,w5],[w8,w0,w1,w9,w2,w5],[w29,w8,w0,w1,w2,w5],[w8,w0,w4,w1,w2,w5,w101],[w102,w8,w0,w4,w1,w2,w5],[w8,w0,w4,w1,w2,w5,w13],[w41,w8,w0,w4,w1,w2,w5],[w12,w8,w0,w4,w1,w5],[w107,w8,w3,w0,w4,w1,w2,w7],[w47,w8,w3,w0,w4,w1,w2,w7],[w8,w3,w4,w1,w24,w11,w7],[w8,w3,w0,w24,w9,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_3 : LevelN true s27_T 7 s27_d_7_3 := levelStep_fast (nl := 786) (nx := s27_x_6) (decHints s27_P 1037 [16119049309941531359,14492352895387564562,14033998203986976242,18099048518876162043,14033712075414240044,18427538144645739214,14705061321103941933,3312714168029752827,18379998551560757217,157049619843362621,16109927552786177884,3310465542733612753,2214785013164883136,16937522786415276429,16104060770771459883,12879942758534462722,16081102110798370814,17353127764178417205,5921667342570074413,16100982189814922300,2157476966157240354,15127223841644011405,13790267650009289205,12474400471057039295,14561509721170911967,17389833158650899963,3314317132515101981,7852629443170930626,16074844132304823007,14253368215805096161,6670393048353734901,9087696765296840540,13763264411696947679,13904054338358039036,13118418434675244927,18240387259733385951,16085939694830674477,3665803735218049074,3665704894342611906,7146649254408433140,17391776892047911915,7646533219339287069,10605398693198900721,3665845631611776497,17522941219625446908,17456760383404524255,16092537895618819117,3312471053425309250,4818768235874934676,17594998882382917116,17461263987326866143,16088315759527277869,3312207170382984530,5971673247791636357,16514133941020863995,17393709928492782303,16088597242186769965,16003368512515863906,18042228893308969695,16129129677487846957,3310272032350797410,8277395310610931479,8587791037699141108,18046732497231311583,16129411152732993325,3310289624553619058,9430317914730454808,8659848700456611316,18051236101153653471,16129692627978139693,3310307216756440706,10583240518849978137,8731906363214081524,3312840489684562193,10583398848675372969,733523320618167805,17555839669696045791,16098730351012039213,3312858081887385506,11736321452794896298,805580983375638013,17560343273618387679,16099011826257185581,3312875674090207154,12889244056914419627,877638646133108221,17564846877540729567,17013419366095473709,15649442881279372785,16135479285634502332,3314297201792632770,13617544948041378700,14538428137310280892,14033233949143870974,18099048518878109179,17492476594335054636,3665809120858795153,12892612363062554108,6633446542696762319,12748507208040102926,13339485056850067391,3310640295070253551,14042102686541618396,17522935640676761295,15195123209121276639,17018747558291229633,4394171896470236348,13961953653997387003,6629578759840124593,14492562625816976620,12955676085357124555,14902057956621406143,13599846756634248645,13590225339776220396,2070737650997587195,15258213044289539835,10167106966253716152,3311503483613294065,12956785431904706423,16411380632061202111,13962224081810214578,6714290641692772563,15194964826868636907,3311587793551882454,12676485040157031309,3138337336017874609,3160730605004182239,11736247785358548764,18090655740493479612,13601679140177378076,2088294720021066191,17203138007900294716,10226880845392171456,15928719448536503007,14895624714425720092,5905857309483972067,16115900314390830173,14262539310039219874,16347875271214322161,6570177098977178562,2232463999647343327,16108808231270022076,13318209326859998690,3311587659079399646,69172541503921278,13946869676623077261,3314284051053920187,6629562600263486862,3312189577515318332,10177075835026750587,17735067777831484476,16348026162880110433,15865615113642716666,14685899467942388447,13744373496972914174,3310408203711861710,15996273499217849326,16094773450491748317,3310162613944828658,11664300077194223423,10199875513190497311,1081134178883526460,16135247504533796288,3314300643038853954,13754801467109940303,17500950619839397566,17708170624184036854,10515922237535555328,17662837333537386511,17358501473766940416,13786077831642484672,17415947253857632509,16083812163019333056,14992425916449289666,71141705092366589,16108581972984528063,5908110158031090146,18291900810322764511,8011338390326677293,11470095142811595487,3312699751840543455,8684942339437944767,17500762961497227355,9221768883456754217,6771745742188835008,14962329100231040962,9010628618072486095,16072415762514185341,18206541222497549298,17450026748654699127,17704127004190673010,16132014746141395789,8716931345338465042,14970193597047026911,895492834258267632,848607]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_4 : List (List Nat) := [[w8,w3,w0,w1,w9,w11,w7],[w39,w8,w3,w0,w4,w1,w2,w7],[w39,w3,w0,w4,w1,w2,w7],[w15,w8,w3,w0,w4,w1,w2,w7],[w77,w3,w0,w1,w9,w2,w7],[w39,w8,w3,w0,w1,w9,w2,w7],[w39,w3,w0,w1,w9,w2,w7],[w15,w8,w3,w0,w1,w9,w2,w7],[w3,w0,w50,w1,w2,w7,w5],[w3,w0,w4,w1,w25,w2,w7,w5],[w3,w0,w4,w25,w2,w7,w5],[w10,w35,w0,w4,w1,w2,w5],[w10,w3,w0,w4,w1,w11,w7,w5],[w10,w3,w0,w1,w9,w2,w7,w5],[w10,w29,w3,w0,w1,w2,w7,w5],[w10,w41,w3,w0,w4,w1,w2,w7],[w10,w12,w3,w0,w4,w1,w7,w5],[w10,w3,w0,w4,w1,w24,w2,w5],[w10,w3,w0,w4,w1,w11,w5],[w10,w3,w0,w4,w1,w2,w5,w56],[w10,w110,w3,w0,w4,w1,w2,w5],[w10,w3,w0,w4,w1,w9,w2,w5],[w10,w3,w0,w1,w9,w2,w5],[w10,w29,w3,w0,w1,w2,w5],[w10,w3,w0,w4,w1,w2,w5,w101],[w10,w102,w3,w0,w4,w1,w2,w5],[w10,w3,w0,w4,w1,w2,w5,w13],[w10,w41,w3,w0,w4,w1,w2,w5],[w10,w12,w3,w0,w4,w1,w5],[w47,w3,w0,w4,w1,w2,w7,w5],[w3,w4,w1,w24,w11,w7,w5],[w3,w0,w24,w9,w2,w7,w5],[w3,w0,w4,w1,w370,w2,w7,w5],[w74,w3,w0,w4,w1,w2,w7,w5],[w3,w4,w1,w11,w7,w5,w56],[w3,w0,w1,w9,w11,w7,w5],[w3,w0,w4,w1,w11,w7,w5,w13],[w41,w3,w0,w4,w1,w11,w7,w5],[w3,w0,w4,w1,w27,w7,w5],[w3,w0,w4,w1,w27,w7],[w133,w3,w0,w1,w2,w7,w5],[w22,w0,w4,w1,w2,w7,w5],[w15,w3,w0,w4,w1,w2,w7,w5],[w15,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w9,w2,w7,w5,w13],[w3,w0,w4,w1,w51,w2,w7,w5],[w3,w0,w4,w1,w51,w2,w7],[w40,w3,w0,w4,w1,w2,w7,w5],[w40,w3,w0,w4,w1,w2,w7],[w12,w3,w0,w4,w1,w9,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_4 : LevelN true s27_T 7 s27_d_7_4 := levelStep_fast (nl := 786) (nx := s27_x_6) (decHints s27_P 1139 [13222509862685618287,17705251848760008181,17348342612422002802,911134228143348557,18213366075091653343,16081774619508662022,1079751260569865980,11664091316584985823,1428449408914805424,7380221888895955268,15914819898874137387,17375696315917551052,16071691157572105053,4183276530529661620,16073615363019881741,8267107169711862306,13631101032272178023,3138037156918537100,16072550112012479245,3439921577241786834,989961845754131191,17560061725359133396,3311189024091884045,11592118826728467629,13117590683616589412,15294462660972170194,3313473624096093435,11664249564998000434,4183265604129213937,13622625871674531773,17370173558593081615,1405368404108329517,8034825873931862239,13032093840040654017,18387626698241126989,14989069509056583951,5485452451498627348,423884319887335276,2240012078675868518,12716762387486621174,12712263267512237559,17559687816738234870,16078118615797952573,1841779907584980995,279100297632212270,15005426627036331514,18000843509846639583,4970007920842059837,16069933212074439487,2801041859562831539,16283431915107513010,13912709006565617743,279044760201458630,13142930945264193020,11668830892374863878,279153885599761375,17443531298117651966,16090847293031067965,1004552086056785824,17640585416759258234,4463945955249430845,16090504740680445761,4307588449872770976,4466778362680524668,3599427759605227377,1205318589826441439,3164881736613565407,7844094545819524910,4463836974210231051,4465266124913893296,18311602266268720593,14105526715042230589,3157850956666099155,1005656546363039581,17680969700338818921,14384742615430193138,18308222818471439171,17360103388961780285,2216041246547198525,11592074392079292447,18303719330369450487,16082985325191692861,3311028709173883939,17546655212731883409,3313730929513450241,1431999743472820129,11259682898074299890,8682010898835169195,15013600090947831752,2579210677847374297,12843686611739354079,16077072987689067487,16140335517932368403,4465533297100716818,13053366250517225265,10537854378993896379,7830275937328929948,17485993184782691180,6597729538017514045,12803803127339506603,4596831353792708088,4465834769061735925,14639552982294590306,16126206452313170911,4466377722299284498,17737109871589252929,14540633379458203725,12365955394048928953,16302451125686942393,14671949903949669343,9580304156859276701,17999397562163158987,1359994367678196628,16104024281481108989,18066690349949187878,12370153060001681981,11285079056798427036,14600439513035999,9290885051646192475,3737727372496648445,9005424345307853234,14749477841112253151,12336271908168482295,8992381939637040095,4466075540687871835,7925244254878673747,14041945865393987460,1327990310984302079,12843691297377625823,15748979775642393231,16126020250761186809,10351789962533142051,3387820927247842490,12336271951288796149,13598113161016587231,2447165300051672524,286698902428241867,16125977050637071663,7925416288849672337,18375776928780115860,12835201389506269805,18067355249205269244,12253728117236943784,12835202638114070476,12379173758620945916,12345193682540819759,17311646684443504703,13273198453714861906,18064013832830008826,13201140957004671565,16069456973422836412,7923823918638297653,4079307515214905234,3467556979400423736,8159946175069351967,18252242409925727713,13406640821166361853,16069720832318764228,17350695886956465312,17612998821147564557,7922433036824878001,3737729115231506354,4905070132297154046,15791554407340068673,343472379276873695,12915743480678583792,7712045013172343519,13168547566906171244,15194953156084907507,4890747541579418550,16076458636805344753,17379918702068417347,12919504606967630605,6971467629122682164,1005647394088465996,1006004735367493370,14702860746964798219,13782949180228820188,15194948552961642747,4917353209632929015,813800555170715359,6967268782791616076,3102400622352392140,5491289570825718988,10109513483152063997,17929638418367394783,4890712867887058849,4463141859613340082,5309718285620]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_5 : List (List Nat) := [[w22,w3,w0,w1,w9,w2,w7,w5],[w22,w0,w1,w9,w2,w7,w5],[w15,w3,w0,w1,w9,w2,w7,w5],[w15,w3,w0,w1,w9,w2,w5],[w3,w0,w9,w2,w7,w5,w13],[w3,w0,w1,w51,w9,w2,w7,w5],[w3,w0,w1,w51,w9,w2,w7],[w40,w3,w0,w1,w9,w2,w7,w5],[w40,w3,w0,w1,w9,w2,w7],[w12,w3,w0,w1,w9,w7,w5],[w12,w29,w3,w0,w1,w7,w5],[w134,w3,w4,w1,w2,w7,w5],[w371,w3,w0,w4,w1,w2,w7,w5],[w12,w3,w0,w4,w1,w7,w5,w101],[w3,w0,w4,w1,w372,w2,w7,w5],[w12,w102,w3,w0,w4,w1,w7,w5],[w17,w3,w0,w4,w1,w2,w5,w13],[w41,w3,w0,w4,w2,w7,w5,w13],[w12,w3,w0,w4,w1,w7,w5,w13],[w12,w3,w0,w4,w1,w7,w13],[w78,w3,w0,w4,w1,w7,w5,w13],[w12,w41,w3,w0,w4,w1,w7,w5],[w12,w41,w3,w0,w4,w1,w7],[w3,w0,w105,w4,w1,w7,w5],[w3,w0,w113,w50,w1,w2,w7],[w3,w0,w113,w4,w25,w2,w7],[w10,w35,w3,w0,w112,w4,w1,w2],[w10,w3,w113,w4,w1,w11,w7],[w10,w35,w3,w0,w4,w58,w1,w2],[w10,w99,w3,w0,w4,w1,w2,w7],[w3,w0,w50,w25,w2,w7],[w64,w3,w0,w58,w2,w7],[w10,w35,w3,w0,w58,w1,w2],[w10,w3,w0,w50,w1,w24,w2,w7],[w10,w3,w0,w50,w1,w11,w7],[w10,w3,w0,w1,w52,w2,w7],[w10,w99,w3,w0,w50,w1,w2,w7],[w10,w99,w3,w0,w1,w2,w7],[w10,w137,w3,w0,w50,w1,w2,w7],[w10,w3,w0,w58,w1,w2,w7],[w99,w3,w0,w1,w2,w7],[w87,w3,w0,w32,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_5 : LevelN true s27_T 7 s27_d_7_5 := levelStep_fast (nl := 786) (nx := s27_x_6) (decHints s27_P 973 [16089656191208897388,2317994354007133344,17641647866500367327,5518437850210608189,1220707194566020395,18437689324601169631,17350695871578946061,17358210837842543677,4890711619377550397,3146913595394350927,12424511309355443935,16087471384709514436,4463634238873927206,16081031811401244532,17821833527910331731,3119996451268016909,4464106130782833732,1221817789105261700,17315255288862746335,10754015621658215741,16119858586600819780,9465993363513539651,17309268376345760479,16110587461119202893,4463124266351459942,18327080987722952917,1104471586265597245,13606412842209864812,4463739990479600851,18308222122564247350,14320245830451453801,13172697818385477844,4806678568214281723,7196565553661170655,796568900735483382,16129192224713688260,824123361945352831,819849605628322783,12745138901766611167,10095693279071190512,7923049862974325956,4779409558549084998,18398295181230031839,5500652101901961997,18264031243944944607,17345161725690423056,10109550087660833588,10148366915114656735,16123764053907857292,5701272683644056752,7923152120106054851,12370207084735319221,7412666867654766476,2174669304379878909,7922868736178004959,17757939007092703011,5618838265582903152,4463458518570880261,17538951870868691750,11978999789806138685,10096695440728788813,3418509397863488031,3327591908499402236,17911061130033308639,17802561161696064365,17442385401118156557,2512871719179063869,2467398525635485179,14606359824820352735,17567194941490504873,16086015596067681025,14331262570642981411,18023283614958093316,17658369983532465709,14475377828488498593,5565054272030131908,11670192102858357007,2289304148394316011,8349662980110073614,16135885031164296688,13524519856257610324,5617456441874840243,16079889150603681749,14797454720898954019,18389850747244745183,12633562270750678829,17590780817537789427,14782570982958948097,16126630988223025101,4463646841895705508,7922943211704405494,12786809013230886712,17741613450677826481,14545998029834233661,18217549624438864349,4751331700126980922,15164710046523512591,18217499314370695612,16104641302487884333,6115833101012562979,3310504029237148883,17816085567002369935,2243342506807489389,2278049501861388084,15756876616584929076,16086201579360439716,1551172416251696419,13002981838921062833,12887970468641307065,17911084913064355510,17645638862310513430,4463322009242269805,12712372056345181031,8864130491217391624,8349643985620240447,10898136551321452024,17992665885258353708,17848550007814965053,4409936189536823101,1021258548197051180,15769270367966430943,4464151047328355290,2307039326754779047,215727492757635547,18312173814498920112,2184786982438298880,6849797264032815074,17362817958654211039,8349485911520801759,1832400397039779324,17079969696774694583,11188979941880900652,1038972687665039515,14245131144473092652,3196163696966684626,593910937040641806,16135723855008209819,15617687381225632131,3108093971884311230,14029756090367217580,7922081036438254260,431342450408090889,2511613047324717345,16649236477335244210,15254296463146821725,12442582851194696916,16075667037268938333,5898391866247590531,17601382445451439493,1039189061546360816,17946648035634327311,17209766070618605040,9359232450324048976,4259879579434632222,17716865025277906253,4273136897094080877,16408267238191128653,6796459733606735441]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_6 : List (List Nat) := [[w87,w64,w3,w0,w2,w7],[w10,w35,w87,w3,w0,w1,w2],[w10,w3,w0,w1,w149,w2,w7],[w10,w35,w3,w0,w4,w1,w32,w2],[w10,w3,w0,w4,w25,w24,w2,w7],[w10,w3,w0,w4,w1,w25,w11,w7],[w10,w3,w0,w4,w25,w9,w2,w7],[w10,w3,w0,w25,w9,w2,w7],[w10,w29,w3,w0,w25,w2,w7],[w10,w3,w0,w1,w25,w52,w2,w7],[w10,w381,w3,w0,w1,w25,w2,w7],[w10,w35,w3,w0,w4,w32,w2],[w10,w3,w0,w4,w25,w198,w2,w7],[w10,w377,w3,w0,w4,w25,w2,w7],[w10,w3,w0,w4,w25,w11,w7],[w10,w3,w0,w4,w25,w52,w2,w7],[w10,w3,w0,w25,w52,w2,w7],[w10,w381,w3,w0,w25,w2,w7],[w10,w490,w3,w0,w4,w25,w2,w7],[w10,w3,w0,w4,w25,w2,w7,w13],[w10,w17,w3,w0,w4,w25,w2,w7],[w10,w3,w0,w4,w1,w32,w2,w7],[w3,w0,w25,w9,w2,w7],[w29,w3,w0,w25,w2,w7],[w10,w3,w0,w4,w32,w2,w7],[w3,w0,w4,w25,w11,w7],[w3,w0,w25,w52,w2,w7],[w111,w3,w0,w32,w2,w7],[w10,w35,w64,w3,w0,w4,w2],[w10,w3,w0,w4,w115,w11,w7],[w10,w35,w3,w0,w4,w1,w11,w7],[w10,w35,w3,w0,w1,w9,w2,w7],[w10,w29,w35,w3,w0,w1,w2,w7],[w10,w6,w0,w4,w1,w2,w7],[w10,w35,w3,w0,w4,w1,w24,w2],[w10,w35,w3,w0,w4,w1,w11],[w10,w35,w3,w0,w4,w1,w9,w2],[w10,w35,w3,w0,w1,w9,w2],[w10,w29,w35,w3,w0,w1,w2],[w10,w3,w0,w4,w1,w199,w2,w7],[w10,w200,w3,w0,w4,w1,w2,w7],[w10,w3,w4,w1,w24,w11,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_6 : LevelN true s27_T 7 s27_d_7_6 := levelStep_fast (nl := 786) (nx := s27_x_6) (decHints s27_P 834 [16559244292565038095,5701104068888244465,6872022329782587887,17677525695775104863,17680339746450006005,15182055559683594301,1092967346155793014,6985839763817980150,14031183508206568975,16072831846847668918,1102253524997748630,16107192228681104886,1587152937019111811,12821106290563931920,9502414322743143175,16500208129070171131,16073371288175942637,3110612671722889110,194418444379600816,4263340881913785088,12755283946411979279,16072831507545372856,10655455411856456342,15027110069375516082,14989622039468254965,4280874513941071317,13980263259805118991,18325069290671559354,15806896859738287076,12406116208452423775,2207033561018489359,18306884362649444597,17839848192048716093,7924372413454715197,12754679295538094025,2809282855982270392,16103513282963149791,1038972517597296243,8897754260225851436,1021244258130436319,4578592852539711711,17374750999664649464,16500788672933412625,17439827475580190287,12876477327868033389,2332630422668959490,16085497145778954027,3121062654373965987,12280736615342792462,18344251831350957023,16085237130566904381,15407821336805233827,6986788764116733701,7923471897406267195,13433658133389143937,12828141459968687695,4196779325140960946,17919941163562692895,4463752614054562742,1181947513980087114,16098747979382454047,449799078624806819,1170358324029546592,14846679808921231243,13177685745540980747,4313890020038410723,11199881291793128734,18099691276695785440,45300870028394656,17807128404309374751,6489471150533327729,11808250897789352463,18060524519325056504,26075879804615229,11592119734833645695,12352794469202784965,13537857098498685920,6489114997570903558,17488009189755641979,1008257346145308733,11520241087411814879,17727258806149309360,4252803290147830333,1099720139300155166,2260260917231154526,16134776776405611870,2506703421718056867,17663363119191343810,1953290136361849357,3205290990787832955,4502362736663387918,4556549847804129503,18065872249282299895,13304723584973618610,10393730427388972535,10046956556753698191,7655541877559588639,1145407376440929419,16211905187617305278,7923733758261577439,11808397658038935451,7922203105636505783,18196476609826779560,7596998380938713197,16073745565633404689,17400903946325587654,16103533034653977709,2169243943495923891,18281201376438236127,16139561799251913533,14340270301331505347,17494518486948247266,17401846554039392061,1581540611928844605,6851647802653405567,12744931796468907506,12911623791297179131,17645874110036471282,3148084269908188525,4467135285787395039,16132158589294553948,16560632333065908675,17430583136232500720,278989199748603245,9158067710213354972,14114055597916778273,4465611641318030840,4465175041688199084,13276037444928047112,17524417807200530432,1431930496805407805,12627316740199798722,2120632147569098224,15263519084061359003,4464152289045893585,220]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_7 : List (List Nat) := [[w10,w3,w0,w24,w9,w2,w7],[w10,w47,w3,w0,w4,w1,w2,w7],[w10,w3,w0,w1,w9,w11,w7],[w10,w3,w0,w4,w1,w59,w2,w7],[w23,w3,w0,w4,w1,w2,w7],[w10,w48,w3,w0,w4,w1,w2,w7],[w10,w48,w0,w4,w1,w2,w7],[w10,w15,w3,w0,w4,w1,w2,w7],[w138,w3,w0,w1,w9,w2,w7],[w10,w3,w0,w1,w59,w9,w2,w7],[w10,w3,w0,w1,w59,w2,w7],[w23,w3,w0,w1,w9,w2,w7],[w23,w3,w0,w1,w2,w7],[w10,w22,w0,w1,w9,w2,w7],[w10,w48,w3,w0,w1,w9,w2,w7],[w10,w48,w0,w1,w9,w2,w7],[w10,w3,w0,w1,w68,w9,w2,w7],[w10,w15,w3,w0,w1,w9,w2,w7],[w10,w114,w3,w0,w1,w2,w7],[w114,w3,w0,w1,w2,w7],[w3,w0,w4,w1,w491,w2,w7],[w3,w75,w0,w4,w1,w2,w7],[w47,w3,w4,w1,w11,w7],[w47,w3,w0,w9,w2,w7],[w3,w24,w9,w11,w7],[w3,w0,w4,w1,w201,w2,w7],[w138,w15,w3,w0,w4,w1,w2,w7],[w15,w3,w55,w0,w4,w1,w2,w7],[w3,w55,w0,w4,w1,w2,w7],[w40,w15,w3,w0,w4,w1,w2,w7],[w15,w49,w3,w0,w4,w1,w2,w7],[w22,w3,w0,w135,w9,w2,w7],[w15,w3,w0,w1,w68,w2,w7],[w22,w3,w0,w1,w9,w2,w7,w88],[w3,w0,w1,w9,w201,w2,w7],[w108,w3,w0,w1,w68,w9,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_7 : LevelN true s27_T 7 s27_d_7_7 := levelStep_fast (nl := 786) (nx := s27_x_6) (decHints s27_P 1000 [18062384665816389519,4465469586004941885,12804214991278304748,15835746437279333877,882128368713662174,13382369020778567391,8924968547945037303,4465611647516464095,500132517064339741,16094589203805353980,17144459804933098627,13107409975267686536,11203720558559736247,502071913885446847,13381275171587749839,8906847990728900087,14028967632272530299,17609355566476491466,17589003198683783789,810916983447243792,17343597533345156875,15910197910055904832,1085635855797832924,17875876747466981617,9291224071797681213,1085632558012632878,4679538259411288308,2157457382684283151,17489924867235188708,4920969657803837757,1004303714375913695,15371553832518803419,14650455556552838878,15267004962204042266,12877615045364386581,10115360477264654560,17086141642438351643,16135005449587809566,7924869431910527398,13310058704203951042,15182796386160293885,12876537762940105406,16081029129223233778,2801005055949586352,13174118586946579954,6989239036375068898,15842303931116082143,4954257858662495103,810912599063362215,15618960389764601355,10177557980756628555,11618719582689227023,1220773528961532895,6863750879928969231,1220527249066766588,15266936299528982285,1085645497118309880,12746048417065587192,3455651593264775408,15266939888533963504,17874736331142263002,17649856595576950576,89492409511243823,15331342795876799455,17874782789057872112,4412947296710496048,15127835050402707471,17514231899188418575,3390380598367290653,194415940967724272,3119916106696633088,12398107464525655054,868630058739035629,16636088167280402348,17491331000557222076,1818886763278483773,4464268639831191552,16130501835404599149,17433100803039738704,15784549766298121485,16636091148724659167,10077664250367751370,16087426060035973599,15819785524957465043,6704694204267680735,16070521128333455965,3441583348191187859,4463370555764444668,13382380181077732398,17018822608384462377,2577993968696292817,12919453293246088446,14006867790568481332,7922433251439660492,1005625655713587075,2765785508449291096,2075541282668930015,17429579535891767603,11682986411310603837,7942462519985547943,16122655707930464746,12298440939403081507,3596755636516175353,2730271137282124094,16325165893118503458,16105503374046076577,7943775706837545171,16757733654316067818,17952438689270456753,1953223577887034429,1984519798140853083,3797461504398308840,810843374864891389,1246597480661934180,13942649617821746372,17370127949675511290,13911408297572032348,17712517662371048948,3696150440044846864,810946178420428619,14269905966347763935,1117157982431202764,293032342691188984,11402541784063818573,13663426425069457228,12281931033625031744,1120336437870027303,17490542650494578935,16080984286978695021,16072471718941342275,15603660849741168099,16087996155566284544,18438826547588493457,15311971559922299965,4464263557826007040,12389634239891562414,4464209889358793771,5497888052255776660,18301968800666164749,6926322854610976991,13897924066857631967,5242666848361399494,14620618726710762348,4463300360996203332,16420008921382576062,15]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_8 : List (List Nat) := [[w108,w3,w0,w1,w9,w2,w7],[w15,w22,w3,w0,w1,w2,w7],[w138,w15,w3,w0,w1,w9,w2,w7],[w15,w3,w55,w0,w1,w9,w2,w7],[w3,w55,w0,w1,w9,w2,w7],[w40,w15,w3,w0,w1,w9,w2,w7],[w15,w49,w3,w0,w1,w9,w2,w7],[w49,w3,w0,w1,w9,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_8 : LevelN true s27_T 7 s27_d_7_8 := levelStep_fast (nl := 786) (nx := s27_x_6) (decHints s27_P 238 [3098479526396017963,14271815045996129382,12455668127583285688,3146938260248013636,6768327138248297742,16117393565829685164,3528803265682472931,17572833806289290207,1006701799191887348,16419876029261017228,4463305553611095821,17327351011499826959,4465393657944338633,17789197903651397588,1008419181566107266,16090408458066903180,18068687905654748915,16122279108350828475,4557062314571657920,1100194690518832095,1117171394582206961,5709986812769410552,8206648439584383247,9168748738012641194,17595828794038285824,5105043146677474320,17370204481841468404,1081002392140367645,12410598157936765633,17631838347468830431,12758460378599841588,14703685164237536754,16095651698797972768,8838222095362946643,13638233818090439350,12989715503443024780,13536642777146659826,17488241873888034290,1008087097369501298,188]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := (((s27_d_7_0 ++ s27_d_7_1) ++ (s27_d_7_2 ++ s27_d_7_3)) ++ ((s27_d_7_4 ++ s27_d_7_5) ++ (s27_d_7_6 ++ (s27_d_7_7 ++ s27_d_7_8))))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append (LevelN_append (LevelN_append s27_l_7_0 s27_l_7_1) (LevelN_append s27_l_7_2 s27_l_7_3)) (LevelN_append (LevelN_append s27_l_7_4 s27_l_7_5) (LevelN_append s27_l_7_6 (LevelN_append s27_l_7_7 s27_l_7_8))))
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 362 = s27_d_7.length := by decide +kernel
def s27_d_8_0 : List (List Nat) := [[w8,w3,w0,w53,w4,w1,w2,w7],[w3,w0,w53,w4,w1,w2,w7,w5],[w10,w3,w0,w53,w4,w1,w2,w7],[w10,w3,w0,w4,w1,w2,w7,w60],[w3,w53,w4,w1,w11,w7],[w97,w3,w0,w1,w2,w7],[w378,w3,w0,w4,w1,w2,w7],[w67,w3,w0,w4,w1,w2,w7],[w3,w290,w0,w4,w1,w2,w7],[w492,w3,w0,w4,w1,w2,w7],[w174,w3,w0,w4,w1,w2,w7,w5],[w10,w204,w3,w0,w4,w1,w2,w7],[w8,w3,w0,w4,w116,w1,w2,w7],[w3,w0,w4,w116,w1,w2,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_0 : LevelN true s27_T 8 s27_d_8_0 := levelStep_fast (nl := 362) (nx := s27_x_7) (decHints s27_P 902 [9831870158366526225,9156734984126009495,1228391741438890256,17350066855459508959,935743141741165859,17496696495394881532,6007534013169536176,3310443127231347724,16071084631085436693,8970176485113534034,14538687449288899659,13505297998807680710,14672107236428065739,17434348725682384373,13241906150417876149,651200637650548020,2256571828168244403,8635600931419528724,10455193403194968193,15064958650683760441,2094689694998666513,13672288217147785021,8880407815860630489,5896291277191622027,12813641703149116283,17976007448295601332,2249996271658856648,15327070579726696948,7490976341185205043,4456577075910890591,15352240387508002447,15824482571480946001,13238249393936391067,15265746823801254872,4481619421162680785,16669561623588368959,14065810583071192883,8313215515174575676,4926500262674293534,6337095871123394122,16410684259216193359,13423873918232632977,14079072022489769120,1490992520543591484,2175776412804534603,11141922946033467153,3596438977162132138,3887927905402035486,5353103909087038257,4450625389854101690,16365678531431941084,7124446060528743921,12097710909888540147,16797918541737798298,14218958168975388209,13423873918189814775,3702778481028146336,4453426846952049868,5427334494934054348,16869985758589489123,12890229426400861745,3357029702035966884,5412416202888956982,16798043856750843841,11141922947137093169,3596438977162132138,12328253906130899230,17388816086589971377,17429348445633615405,5439359503133943341,651200637650547891,2256571828168244403,12913145420152238356,13617046458225422196,17590841993203166704,2112571126219731777,6040887684016855477,6133090518775977389,8148554726094910749,12757365222332372906,14343807551908355517,1644215315116146456,9078268464665158367,3295910820395945724,18316066777225064381,16627690138406475184,3976100007582555920,11276059624344514879,5506895518336788238,14678440926289554443,11335829709511162612,17680934690282665292,13885842576289871242,14564513660195389622,1661731467082625272,1]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_1 : List (List Nat) := [[w10,w3,w0,w4,w116,w1,w2,w7],[w10,w3,w0,w4,w1,w2,w7,w136],[w169,w3,w0,w4,w1,w2,w7],[w291,w3,w0,w4,w1,w2,w7],[w137,w3,w0,w4,w1,w2,w7],[w3,w0,w4,w1,w379,w2,w7],[w3,w380,w0,w4,w1,w2,w7],[w493,w3,w0,w4,w1,w2,w7],[w45,w3,w0,w4,w1,w2,w7,w5],[w10,w205,w3,w0,w4,w1,w2,w7],[w61,w3,w0,w4,w19,w2,w7],[w8,w3,w0,w4,w1,w19,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_1 : LevelN true s27_T 8 s27_d_8_1 := levelStep_fast (nl := 362) (nx := s27_x_7) (decHints s27_P 881 [12732032667709253393,13988486863051910416,12759098072992018680,11177256073777240861,12455790726490266397,9366021407316618379,827157466662487469,1287783961920292012,1120307932939971329,795754813845172471,14821540702495786156,1928011321852919642,2098285180379384239,6752544952852094363,15765649151417420629,801836871337083386,795769664482621538,14041146951114732516,4749135976181451821,5570173331881205312,17811171168883142459,16430508183367090660,5565126680917327393,16432303200583517252,13964560807109202098,1202754743609449501,1233862594585173637,12857291853489144292,17643149968085773094,17347215668480265616,16432303200583516518,17735293009154588084,14488040753240853648,7719702866644452428,7419978685757846123,3313931206601143647,4489439999565096167,12856412109002761435,16437721757748400374,798861929040974082,3310629447800246626,13296960562931205144,2179940424400281220,495992171309085195,167420633080933570,9530827628516954658,10444453051940201502,6162884467566267725,805652526445528248,15909264072356424546,13886229949171686852,13727503876465555398,13072584891169161700,5441549399069906214,6992705816096977640,14706049254655127569,1711661551516917185,16223058008948083473,5598507318672393302,5938935857919875950,1711820930567697621,11318969850085765484,1230595966127904449,9430279796570330817,14322795342174209733,4663126344794683076,10119861909697856002,14407322039366842127,4920957437927052997,9153197734202379227,8500763165795598894,15803647430481178389,6173687555850312181,2205597602625739692,11031116889951419077,1971394001991958801,1842438637873093403,2167834172464719406,12803763820695687312,12804214991172440069,17429030729905020421,11029616434475282679,10022216782889095698,896763174422535051,3310457021808169441,17350065646093422536,15663288082529050518,17496796636936327890,17703929616818442081,5943081]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_2 : List (List Nat) := [[w3,w0,w4,w1,w19,w2,w7,w5],[w10,w3,w0,w4,w1,w19,w2,w7],[w10,w3,w0,w4,w1,w2,w7,w26],[w3,w0,w4,w1,w19,w11,w7],[w3,w0,w4,w19,w9,w2,w7],[w3,w0,w19,w9,w2,w7],[w61,w3,w0,w4,w2,w7,w26],[w63,w3,w0,w4,w1,w2,w7,w26],[w63,w3,w0,w4,w1,w2,w7],[w3,w0,w4,w1,w2,w7,w13],[w17,w3,w0,w4,w1,w19,w2,w7],[w17,w3,w0,w4,w1,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_2 : LevelN true s27_T 8 s27_d_8_2 := levelStep_fast (nl := 362) (nx := s27_x_7) (decHints s27_P 964 [5748895437695949745,14092571864506490651,3368938425275632823,14680521541718178089,18136296974277067974,15045101802099210541,17697226761773732089,11477970321839728941,5794925506863019605,1971199343521035701,2383135575976980959,15088766293618200939,1277638772224537298,2159808009705560241,11528104529379532093,15829268182691346614,2270371491173044652,2995550541759601368,878728759613791728,6586104337413562208,5721290864166902555,6489558860600184844,5701186684421274223,2602501756373937948,15119659098442879199,13309335227155619315,6164118074325388728,9366027970584317429,2450009430758530989,1958602950854161840,14568579300459114270,5446454907348576521,1034483533776238905,4746542226429510121,2812540855589646773,6557717910524256696,1953255035376442139,13673418579791321947,184366112746439089,12856404756790370736,6557260986374840326,17771086449099873051,3067682532628814381,410302672614363817,792827057065202322,13092493762296702466,12731683508157358085,410304434978951712,17319466596288917278,1971199339594398509,125999763184552336,12805343094378278384,11736299198756550065,17417030582408358158,649029479042864157,12804214986062695177,17316868083453472245,14640628107190841400,7377377439471633648,5790251550224812432,10388975256505176800,18018720806113848841,3311236691531534266,6564842761827713259,12804215021916195072,1971199340019670533,2450689510068329307,1953255354087662288,15501125703358113115,1157426113343856130,5624505412243927775,16213754361416900653,1445850416386610353,2072044029232614164,5864074918879936988,76846095872886753,274965021910305902,7710212052161183756,15004590666693674672,801424894178897154,13486576519381826414,3449882591416417359,14263427992880612528,12889372549590334176,13892492969811594763,6992032880662727693,680763861864982,6579977817208979462,626000945210923803,2158878617913864671,266240744756731909,13153634297515012155,250855453437374312,7729414039841845323,5255815873229537028,18213602028466213360,2165320740630420512,628446123421367163,4260671394729949168,11109809314738076335,4252118758481175263,13182044563872993503,12712263927522889611,13308201786015771398,1097546929078317064,2159538]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_3 : List (List Nat) := [[w494,w3,w0,w4,w1,w2,w7],[w495,w3,w0,w4,w1,w2,w7],[w61,w3,w0,w4,w1,w2,w7,w496],[w3,w207,w0,w4,w1,w2,w7],[w61,w3,w0,w4,w1,w362,w2,w7],[w206,w3,w0,w4,w1,w2,w7],[w61,w3,w0,w4,w1,w2,w7,w5],[w10,w100,w3,w0,w4,w1,w2,w7],[w61,w3,w0,w4,w1,w11,w7],[w10,w8,w0,w4,w1,w2,w7],[w8,w3,w0,w131,w4,w1,w2,w7],[w8,w3,w0,w4,w203,w1,w2,w7],[w8,w3,w0,w4,w1,w43,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_3 : LevelN true s27_T 8 s27_d_8_3 := levelStep_fast (nl := 362) (nx := s27_x_7) (decHints s27_P 842 [1202825120781218273,2234085241223648321,12762288595197348881,1289069012415872539,4686862588476214046,13969071759468572993,6620296941556321309,1260534968733917214,4256940690665177345,1530148487519138785,660094010687295505,6917635383916364334,6129710645942879931,12684026267577330437,6141728798203911691,4229912813731749819,12731753887280334000,15910597614151786603,11492266395035229389,17559636079485674778,13478059845537324301,12698831996247370496,1230955826248353027,17413218468312911888,17370730193516969005,10525218087951744045,9007660613689490,513161895574110214,1374921566732360539,12759845913932942099,1593730142995615920,8941365729137902028,6548516505814917393,1005341502491571936,39134573854438765,265777594599125099,4260675008897994501,1639675404258840853,17388885355814515131,17429417714977307693,18397731745944407085,2315056622760787213,485087401583819695,17417022527956377435,6177621894176512980,1035588988853823890,1971282009091972960,1561044133263399707,6392256429022860245,16093815163373574175,6321031736817180241,16552172244446841739,5425440317381364624,13970641150978196080,14041942170441466301,2450009422338916357,1971199339589383600,949682068690775070,10513004488140384521,4475270839588851742,1971199340019654688,5756106172476274096,6122871636180950096,17928692646727186639,10156812440763420572,6120925268639064287,18000860176899110847,5881946669269966676,1007063702504591134,13245505638111765786,17302611037645831332,16268723643336692481,2157443951245123521,18189315400552775126,13889900451377183756,2187358588445455056,4908387168660093964,1500016894616719725,9012007373154621711,6155784146648858108,3440100247558143277,12754488887144198398,12822138264647241750,9012082139945309105,16113050394414578956,7866993907554505585,16355683329770352061,8148549167]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_4 : List (List Nat) := [[w3,w0,w4,w1,w43,w2,w7],[w8,w3,w0,w4,w1,w2,w7,w5],[w8,w3,w0,w4,w1,w2,w5],[w8,w0,w4,w1,w2,w5],[w8,w3,w0,w4,w1,w24,w2,w7],[w8,w3,w0,w4,w1,w11,w7],[w8,w3,w0,w4,w1,w9,w2,w7],[w8,w3,w0,w1,w9,w2,w7],[w29,w8,w3,w0,w1,w2,w7],[w10,w3,w0,w4,w1,w2,w7,w5],[w10,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w24,w2,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_4 : LevelN true s27_T 8 s27_d_8_4 := levelStep_fast (nl := 362) (nx := s27_x_7) (decHints s27_P 951 [1225278238838817025,11236827501032378720,16154494339714048081,3316463378700238931,5766047900458041355,918827783899971857,6152023012600037596,13942050093257700277,1517462049086598164,16076372338176774557,1423689634415382866,16238878279008551647,11742393407550854481,12042045719650489788,7907596727425653919,3254399206347306429,6679108024425804255,8205526614023535375,16133897108316087037,1277915181779853169,1967810338725422065,1250893581633317649,13599740318131928005,18140751970353044715,16858032792749746205,2187882977764409823,6667612181183455036,12114118645397842718,2045161015038914140,16939602888430514620,15572880721245377985,18141567817048031711,10511221609467803677,16121788382648001984,14164347739465564817,16085765353494879731,16942080523477698193,3340713377708675551,3678397585778446815,1585380904605628371,2502063998320708626,572470483746767347,16347991837679489217,9015412573045530106,15037251412586999054,7866994121580201943,13892214507213450748,17493609458021282032,4423062038284971331,14410475695278733267,472696595138804879,13893094552315674668,16088263250499453133,15149965650426720978,877241988220436711,17974393753607130671,4552023347749380057,16123704508606792948,15554042430394922967,8069601771501465079,3318061096953573312,17351858387449447135,13175186691826060514,12733598418586030256,15088797079632469856,13621732957839736091,3312610494984069599,9653144588563595069,16134704233589756205,4408452010934664930,18193748631846976621,3273322181589662845,13649774321687444845,13668691910856764781,13054279437345947183,14559188476177910770,2157302415464213887,2157987707023797607,2158528101839322426,1995641895892290650,18190589556448660492,16346200970167585804,2237164480626414256,6349506416642667003,15618249625780085471,16345690796760837616,500127985664315328,14970193631374150908,3245175532002797264,18145232469505149966,12821971473341966877,7865203282882136941,14825409470157106558,3270413759705447551,1995649616744088272,16138101676765723423,873184988857890258,16139208499701873439,1008365813295345906,15559868417582489590,5844299080828765666,1702887651926613169,12762849345378109121,10327283485316684731,7493760196758426904,14933124087748427567,8502004001379654384,2280789673307253979,2159683071159639550,2282535539479617514,1261570441345104600,1144420613360588225,15203922874771409136,2297397862450724655,3390702483597636083,3403346925253762559,17776235301315747069,17848292895340306401,18311387809886363602,16365987716193557277,17736265071849053682,12817235872166633403,8980527235096198640,12817186801101617934,12919477919926437837,14680537081516366908,7478166126036699590,16126081695324164192,2579211265720343729,2250870987063083487,2157738927454428980,11]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_5 : List (List Nat) := [[w3,w0,w4,w1,w11,w7,w5],[w3,w0,w4,w1,w2,w7,w5,w56],[w110,w3,w0,w4,w1,w2,w7,w5],[w3,w0,w4,w1,w9,w2,w7,w5],[w3,w0,w1,w9,w2,w7,w5],[w29,w3,w0,w1,w2,w7,w5],[w3,w0,w4,w1,w2,w7,w5,w101],[w102,w3,w0,w4,w1,w2,w7,w5],[w3,w0,w4,w1,w2,w7,w5,w13],[w41,w3,w0,w4,w1,w2,w7,w5],[w41,w3,w0,w4,w1,w2,w7],[w12,w3,w0,w4,w1,w7,w5],[w10,w3,w0,w113,w4,w1,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_5 : LevelN true s27_T 8 s27_d_8_5 := levelStep_fast (nl := 362) (nx := s27_x_7) (decHints s27_P 1012 [12819989916003826812,2288385785300231674,10889136687380479164,18154170488084888991,9005813730452287967,11254069619536400607,14542941017371278460,8956285803847088071,14175014645703384563,13976334070521306167,12360630127435394716,18065225494645427147,12322906170475650093,2291138124044291931,13970097857735934460,13978082376617303541,16117815708898811083,2160851369309630897,17816171122709880601,13055368772001448253,14642301632878988156,14540606599983839171,2160806184670906822,12374708408028936572,2256567430054624435,18211635350841637328,2290981952907328961,8992304703643043791,13532098326834224236,6475084512658038219,16103969892641558908,2157947562155176833,14777400491592900411,4019406252626721223,14599730780044772299,17510544880382356377,14101297361392570113,17636583864229217478,16090291909822286877,4115725884859216947,16230393888777302479,11276093847540374636,13487837401339305084,5506964925994285932,811989386169896044,10583296861609921388,485087745944873909,4464558844159528861,12402343559918537763,5498263887035626693,5498826837525918916,16076597344780548292,12370152449832497361,2157483365068684188,15221591441501445917,2160246628026299359,10511399528651939751,1431970125219564788,13542673686072475135,14607918985102090171,16117147872330894009,12356129951986600912,17576336476032694730,15122818950560966957,14605379662864172533,14714350368481524948,2158566527089843700,17929357078041845613,14608791795941002444,10136225955970878968,10019649055679781837,13886540263681606319,16983612691036466214,11514009599650953905,16076431826713783807,4463106673308726961,11249634537521626993,7979157839608924046,13411626282131327926,11671300671183495674,13627313829188512539,5506894220921777947,17767227329961492959,2584803339008965405,14539716225374039537,14539811781909978249,7812703897435556295,12847762879585086540,18289645557267524390,17643149841019838352,15352662607111515421,8871522595595112697,13910331087507473759,13169870879825838422,17658506091719106043,13886505050836409680,2158054213339182788,17370139937352048505,11279766706805547581,7801576424465001548,1126455226436858382,14182083575784994009,10961188371435298298,17992407766327882463,16082985340207313469,2161044885707029650,13243591902937276220,15123012490364762060,14179238937835060149,17302473166584263878,16085501200395415069,4476011591012433104,1125280941822239199,5747144949964536277,11465634637818830332,13598550199431314357,3323083425044678604,1996674980843068859,12114115360511998901,18064465429085352671,14934567450008568381,13527593968142716403,845472296015169200,15050813414148596191,16099838689617433533,435355889258330081,5405167296448581819,919262136876925104,75347748568547548,13578879672442924550,1656770594372984315,11335834976016117947,2256577062310573327,11670251335115034876,1125228987065095439,5833585530977249749,2288143047401271839,2160845253729189082,10511224706403786711,10465797850464394746,18361421495692239839,5832758900052415037,1090422030143393741,5833321648057426421,17302637302805295135,18023314577865957281,2271835089330355485,15122930293304471034,5552408337550800094,14824774637486006221,2003343299802423067,18420249683683631583,15068256270097178497,12254749912632239281,2249989033492970265,6142336916438319600,15119108286730542353,12959316533141418451,2106940066518194359,636853]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_6 : List (List Nat) := [[w10,w3,w0,w4,w50,w1,w2,w7],[w10,w3,w0,w50,w1,w2,w7],[w3,w0,w50,w1,w2,w7],[w10,w3,w0,w171,w1,w2,w7],[w10,w3,w0,w4,w1,w25,w2,w7],[w10,w3,w0,w4,w25,w2,w7],[w3,w0,w4,w1,w25,w2,w7],[w3,w0,w4,w25,w2,w7],[w10,w3,w0,w4,w115,w2,w7],[w10,w35,w3,w0,w4,w1,w2,w7],[w10,w35,w3,w0,w4,w1,w2],[w10,w3,w0,w4,w1,w24,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_6 : LevelN true s27_T 8 s27_d_8_6 := levelStep_fast (nl := 362) (nx := s27_x_7) (decHints s27_P 837 [13668781240090212369,2454861379485293341,4465566747492029649,2133331677535787893,15829268325756636827,10064660802732612524,9366021407334588332,2157648501427324333,12817539049992556958,1897105204671553014,11664060874130279697,13459494930271763991,12709047300131503833,10356301894390888697,12395582309589776827,14335484688514478559,18072306263159257338,17320766034427019037,15415926747395284920,2408038097221708687,16075495374492472529,17428682394312786531,7721054784453766729,11633327035735398671,4463100305647694241,10094083950876156230,1639618958442197233,16839501849330386174,1121075108589190587,1100863984384806390,8133472297043566070,7740299082623685092,1624419272184889361,4465567365299114271,2128940384160549766,10021054541001989437,12857530842984022751,207074166815337976,14822756909040213492,17920139074446340378,2270371508352963357,2158316417673288408,18311062903802892718,1254447197355704801,16279370344938148337,4604077668667617359,17888139587679627000,17943149133550288941,13616703605745585681,2808841952083964527,17429247011885679327,1296332072982535974,11524762015434246942,1225261677446828539,1585572737776095488,753190881553789243,16126830634331032494,792635814491193618,1576330285580042304,626000601607811089,991033865340488448,1289074066786902220,1779204433390868559,15509818687400644895,2250396917900113632,17297871928733916929,12712254408582254893,626065235340454662,16218011675196589199,1897105204657099155,2272929499042774814,12760299849043237649,8878830739068878363,17849931261179179231,1008754499822256429,12963813535550241691,1287809555435036919,2375567339694274546,8354478213997662075,1235743253308966897,4466009382392688959,17081574433465766359,2113266937709006321,6754754409745329237,13309635614279282165,15361198962255601496,17380219543589295601,2734008169581902125,5935622460527301089,1359982831246636127,17668148370171010907,4463371958425179616,1769640867098910568,16005218125410606581,17712408789779608031,3314103237881098013,1584670197047227761,1359829746700382591,3310813224132089341,16083183709765853153,1309970449860263698,17464733896526724623,9044057495323172832,13296929705560847179,7388999682113890169,2459773756956201249,8938270816067657522,12817107045293429713,12745705381830929904,2108298100783755736,13310587860077484829,15265744586157177277,372844092115]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_7 : List (List Nat) := [[w10,w3,w0,w4,w1,w11,w7],[w10,w3,w0,w4,w1,w9,w2,w7],[w10,w3,w0,w1,w9,w2,w7],[w10,w29,w3,w0,w1,w2,w7],[w497,w3,w0,w4,w1,w2,w7],[w47,w3,w0,w4,w1,w2,w7],[w3,w4,w1,w24,w11,w7],[w3,w0,w24,w9,w2,w7],[w3,w0,w1,w9,w11,w7],[w22,w3,w0,w4,w1,w2,w7],[w15,w3,w0,w4,w1,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_7 : LevelN true s27_T 8 s27_d_8_7 := levelStep_fast (nl := 362) (nx := s27_x_7) (decHints s27_P 854 [2157739556782489388,13021227937383134158,11207692024526379897,3310148884453095323,3312309755072868496,15869983564597255041,2161656911095651389,12745708385041480731,17879144478266601961,4552156226040708481,16109707858175589364,2133349552864755218,15054074372784578333,16112642576771379665,8871699298445276962,17848400701327883581,15546212067057344470,14144329445040171638,72866150366426186,4703073141795490560,13313647512318520820,12442561127906853297,16076374764745564123,2087347724306008610,11212797144190620383,1052467489973967835,15829268184030719707,16130728025823959931,14244184110587753281,11181747324378557946,17921665122103437239,13308289804781232173,17428839101661099624,17450883556859102276,1120406442847409119,17352242349645820338,10055301547691850538,12403808319081855839,1115559197337116588,12613730156309848306,12123109804522679794,13380450357589543819,11201065765219842487,13238814587796643707,1048006233730625773,12417319139458133115,1115521581066891999,3310835317437676978,17712851663426083715,8771494377489657318,2390831066923972235,2375868389692846219,16076435356415823643,13109337190452086449,12830510111615660521,16098994216841442775,16770142631550122770,8872363626585385393,11867938721164571151,13351931068614855179,2072742411356616340,16878986800891420433,11533686889041313425,16797918541737798298,1306786259620994609,11862686250688722099,14080868812088478628,2208140183667465276,14636132067467735529,12911250463721912015,3596901854638417891,16662812747644398110,11808207556138087857,2512968038734569013,15217084486247792116,6574746264802901223,16414551077923019547,17503836380524129777,17704127004102126141,9502404096275111800,3310628925019219567,1971181869524772819,6812471988450908955,6590870132147034971,2198237867988344603,17808041724538199579,16704745959035705661,1971237953322383238,13096365320537054043,4918460439464739249,5072250223425651896,797331408670470470,2072179323930678801,16437721998423219985,1231947663722683924,2165652960586097796,17302865107852588772,13029951858761962525,16070019887555015891,3314581014896832834,4903088154515046708,49647396492436582,15874586488247902731,16449384575899323451,2158267472618324001,2512916361840287530,16725882567509229052,4486851034181738059,4273136493167510018,77]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_8 : List (List Nat) := [[w22,w3,w0,w1,w9,w2,w7],[w15,w3,w0,w1,w9,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_8 : LevelN true s27_T 8 s27_d_8_8 := levelStep_fast (nl := 362) (nx := s27_x_7) (decHints s27_P 184 [4818576891663844420,7362837774015180980,15110940984801377780,16085201947426271668,18240386817037563458,16069439971418647357,4819096929847675457,12949208834515394366,3310905290531872242,9359751329814404899,17302865107852588158,4818673756053303867,18105278974783208266,16128566726997561901,373235006829297218,12710915227922917496,4818647232527236864,4259082652269427525,17438024627699074188,15254224806677331469,17569069268211053780,16129991668028886301,5184908167355469459,3169480663797604388,6065771334208458226,5307318383332]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8 : List (List Nat) := (((s27_d_8_0 ++ s27_d_8_1) ++ (s27_d_8_2 ++ s27_d_8_3)) ++ ((s27_d_8_4 ++ s27_d_8_5) ++ (s27_d_8_6 ++ (s27_d_8_7 ++ s27_d_8_8))))
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := (LevelN_append (LevelN_append (LevelN_append s27_l_8_0 s27_l_8_1) (LevelN_append s27_l_8_2 s27_l_8_3)) (LevelN_append (LevelN_append s27_l_8_4 s27_l_8_5) (LevelN_append s27_l_8_6 (LevelN_append s27_l_8_7 s27_l_8_8))))
def s27_x_8 := toC16 s27_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_8 : 101 = s27_d_8.length := by decide +kernel
def s27_d_9_0 : List (List Nat) := [[w3,w0,w53,w4,w1,w2,w7],[w174,w3,w0,w4,w1,w2,w7],[w3,w0,w4,w116,w1,w2,w7],[w45,w3,w0,w4,w1,w2,w7],[w3,w0,w4,w1,w19,w2,w7],[w61,w3,w0,w4,w1,w2,w7],[w8,w3,w0,w4,w1,w2,w7],[w3,w0,w4,w1,w2,w7,w5],[w10,w3,w0,w4,w1,w2,w7],[w3,w0,w4,w1,w24,w2,w7],[w3,w0,w4,w1,w11,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9_0 : LevelN true s27_T 9 s27_d_9_0 := levelStep_fast (nl := 101) (nx := s27_x_8) (decHints s27_P 895 [3596439256244100683,5460036477347573534,8495112018685375307,825987715570905271,14113222142159172451,3707855794607475773,12818122576363420023,7136849096145056228,4450643010306388883,14335858410798658508,3596439247654161995,71577433638301982,8206436557936032119,7740318733056215838,13811689306901833922,16029638696713183413,4944401813369785099,14469160456848098374,5571479734913452237,12856406844868759364,12891355406549510342,7225155838557241524,14739398178030537868,12819449009918440516,16771992911981789408,824687310734573329,16191687554912795623,137578258238662848,7363137315241918617,2517845735020124974,5404854536391357551,1975657149259624505,15273510673731084123,49610011921802230,7399531859969947060,14725581238616613622,7052580236392389659,6196829370475486717,1614007594573850864,4701770194458589515,15860495205643804848,17338761747357228059,8583281523905196443,7363216478657644945,17409492683153169254,17417022737751250717,7568587112150932325,7712045317261843262,13092445386748392422,3544789526639247121,13174177379761867645,15744336699152266768,12753562873389433186,1886757077935322572,3247428581357646205,13915550414007283953,9064045895444069791,15192855407592570364,6561657760738423031,17870229914961854943,1111739257176346477,17499597464482910043,12752803628343489968,11814850364851943365,15832878529784499007,9212671666456752617,9358348213019456764,10961193667733757433,13242939692283632764,8979506390464321483,11478404849020158655,18045761231201729586,15477137764911115429,13169195872612382409,15831484133135354096,13456680743626988473,16085158829213134699,14545722846499950641,15858051688752269789,1949979411922737999,17343726228732157771,12976332736329539417,13111842604281748221,3593744456542910367,14618053119067297387,2094806156935410940,15099184643161828593,16111341036771585306,12813481872514219057,12505121685241704921,2114424429669756845,2161078624147322959,18281078299330186020,2159682521390820803,2189285011174108481,17430034411280408051,16479693444570701783,4746566291140856679,8207399062570656949,16577270284826408715,13780104310543338549,5425498570262262589,17775456071811642207,12652298550099319653,17632919850521861631,5425446445673829405,8586384753827008991,13770634216367975879,33933045395895]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
def s27_d_9_1 : List (List Nat) := [[w3,w0,w4,w1,w9,w2,w7],[w3,w0,w1,w9,w2,w7],[w29,w3,w0,w1,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9_1 : LevelN true s27_T 9 s27_d_9_1 := levelStep_fast (nl := 101) (nx := s27_x_8) (decHints s27_P 176 [6967266583968264679,16081874260681217014,863125410775879329,12733659050847609311,8410321995130369632,1012008853364935582,16191582003060935564,14296267946787212096,5532898404554296520,16772611459502064047,2159026200648325489,13957139857955308708,7395437361491867640,10311968213392853494,16193107486673177714,13957935516695346784,13959122669388045816,7054710744379601336,4746676335061928990,14260224297778421234,488]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
def s27_d_9 : List (List Nat) := (s27_d_9_0 ++ s27_d_9_1)
theorem s27_l_9 : LevelN true s27_T 9 s27_d_9 := (LevelN_append s27_l_9_0 s27_l_9_1)
def s27_x_9 := toC16 s27_d_9
theorem s27_n_9 : 14 = s27_d_9.length := rfl
def s27_d_10 : List (List Nat) := [[w3,w0,w4,w1,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_10 : LevelN true s27_T 10 s27_d_10 := levelStep_fast (nl := 14) (nx := s27_x_9) (decHints s27_P 55 [17455683099155902283,2219261412939008855,13207848215286970239,18216152619103334580,3959995371845766385,14729654848919719691,2219298184412203806,33865430653174]) s27_cfg s27_l_9 s27_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 11 := lowSearch s27_B s27_l_10 (by decide +kernel)

def T_raw : Nat := 12295033360196379191
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s27_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 9) (p3 := 11) (by decide +kernel) (by decide +kernel) s27_B (by change LowN true s27_R s27_T 11; exact s27_L) h hlt

end PEqualNP.Outside.V_meta_130945__k13

theorem PEqualNP.Outside.V_meta_130945__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295033360196379191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295033360196379191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130945__k13.upper, PEqualNP.Outside.V_meta_130945__k13.lower⟩

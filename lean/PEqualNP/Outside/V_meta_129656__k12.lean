import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129656__k12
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
def w1 : Nat := 17361641481138401520
def w2 : Nat := 18446462603027742720
def w3 : Nat := 18446744069414584320
def w4 : Nat := 18374966859414961920
def w5 : Nat := 12297829382473034410
def w6 : Nat := 18446744073456906480
def w7 : Nat := 18374686483949813760
def w8 : Nat := 14757395258765525184
def w9 : Nat := 9838263505978427528
def w10 : Nat := 3674993371882992384
def w11 : Nat := 4042322160
def w12 : Nat := 4919131752989213764
def w13 : Nat := 1085102592318504960
def w14 : Nat := 281470681805040
def w15 : Nat := 17361641477096079360
def w16 : Nat := 5787213827046133840
def w17 : Nat := 12297829379609722880
def w18 : Nat := 2863311530
def w19 : Nat := 12297829382304604320
def w20 : Nat := 6148914691152302160
def w21 : Nat := 13889313184910721216
def w22 : Nat := 18446744070762025040
def w23 : Nat := 14757395255531667456
def w24 : Nat := 18085043209519168250
def w25 : Nat := 18446612720724707464
def w26 : Nat := 18085043209350738160
def w27 : Nat := 5787213829741015280
def w28 : Nat := 12659530243715891200
def w29 : Nat := 18446727516610621680
def w30 : Nat := 723401728380766730
def w31 : Nat := 11574427654092267680
def w32 : Nat := 18446744072277895850
def w33 : Nat := 723401731075648170
def w34 : Nat := 18432388630850633676
def w35 : Nat := 18085043208171727530
def w36 : Nat := 18446674533894045888
def w37 : Nat := 18432107379212156928
def w38 : Nat := 6148914689804861440
def w39 : Nat := 9838263505843683456
def w40 : Nat := 3435973836
def w41 : Nat := 18446650250148948650
def w42 : Nat := 281470681743360
def w43 : Nat := 71776119077928960
def w44 : Nat := 4919131752921841728
def w45 : Nat := 868082074056920076
def w46 : Nat := 8102099357864587376
def w47 : Nat := 14468034567615334600
def w48 : Nat := 18446462603027795148
def w49 : Nat := 1085102596360827120
def w50 : Nat := 264913582878960
def w51 : Nat := 3689348814691381296
def w52 : Nat := 14757395256676992068
def w53 : Nat := 13527612317570695168
def w54 : Nat := 18446744071301001328
def w55 : Nat := 18446744071705233544
def w56 : Nat := 72057589758750960
def w57 : Nat := 18374966859163299840
def w58 : Nat := 187647121205930
def w59 : Nat := 8608480567613223024
def w60 : Nat := 18446744070559908932
def w61 : Nat := 18446462602775101440
def w62 : Nat := 18446744073709486080
def w63 : Nat := 12731870419501494448
def w64 : Nat := 17940362863843014904
def w65 : Nat := 13527612320535064752
def w66 : Nat := 8608480565726806016
def w67 : Nat := 868082077290777804
def w68 : Nat := 14468034567480590528
def w69 : Nat := 14757395256609620032
def w70 : Nat := 17361641479790960800
def w71 : Nat := 17651002172490708212
def w72 : Nat := 18446744072109465760
def w73 : Nat := 17723342345244569840
def w74 : Nat := 71777214293606640
def w75 : Nat := 18157383382171971824
def w76 : Nat := 10127624197330734220
def w77 : Nat := 4919131755279862988
def w78 : Nat := 17361641478443520080
def w79 : Nat := 18446650245854003200
def w80 : Nat := 3689348817925239024
def w81 : Nat := 17940362861956597896
def w82 : Nat := 17723342341202247680
def w83 : Nat := 14178673876263027908
def w84 : Nat := 14757395257822316680
def w85 : Nat := 11574427655439708400
def w86 : Nat := 14771750701624246512
def w87 : Nat := 3674993372084322048
def w88 : Nat := 6510615555426900570
def w89 : Nat := 17723342343897129120
def w90 : Nat := 18085043206655856720
def w91 : Nat := 6148914692668172970
def w92 : Nat := 10344644713436413952
def w93 : Nat := 17651002169526338628
def w94 : Nat := 9838263507123752140
def w95 : Nat := 18085043205308416000
def w96 : Nat := 14468034566537382024
def w97 : Nat := 18446727516610560000
def w98 : Nat := 4557430887737720832
def w99 : Nat := 4557430888546185264
def w100 : Nat := 4629771064601276656
def w101 : Nat := 5497853135693827148
def w102 : Nat := 14178673874107122756
def w103 : Nat := 18432388630849847232
def w104 : Nat := 9838263506045799564
def w105 : Nat := 6872316418017198080
def w106 : Nat := 3472328299461538032
def w107 : Nat := 17361641477904543792
def w108 : Nat := 18446744072648442048
def w109 : Nat := 13889313185112837324
def w110 : Nat := 6148909175066849520
def w111 : Nat := 18432107379211370496
def w112 : Nat := 17361658038237327600
def w113 : Nat := 1085097073538173450
def w114 : Nat := 4919131753123957836
def w115 : Nat := 18374686483949817600
def w116 : Nat := 4210752250
def w117 : Nat := 1085102592486935050
def w118 : Nat := 18446744069583014410
def w119 : Nat := 17361641481306831610
def w120 : Nat := 17361641481340517628
def w121 : Nat := 18229723554993205488
def w122 : Nat := 17578661995559780352
def w123 : Nat := 14757395255733783564
def w124 : Nat := 3038287259199220266
def w125 : Nat := 17361553176610775200
def w126 : Nat := 18446612720472064128
def w127 : Nat := 18432107379212160780
def w128 : Nat := 18446612720724705408
def w129 : Nat := 17361641479251984512
def w130 : Nat := 10344644715727063176
def w131 : Nat := 18446556422293422080
def w132 : Nat := 4629771063994928332
def w133 : Nat := 12659530246410772640
def w134 : Nat := 10127624195174829068
def w135 : Nat := 6148914693847183600
def w136 : Nat := 18374967954631622640
def w137 : Nat := 17361652519204354810
def w138 : Nat := 18446744069616700428
def w139 : Nat := 17216961135462248174
def w140 : Nat := 14636694497194224
def w141 : Nat := 131352984842352
def w142 : Nat := 123630380970224
def w143 : Nat := 18432332555756814528
def w144 : Nat := 14178673876195655872
def w145 : Nat := 9838394858963269880
def w146 : Nat := 1886417008
def w147 : Nat := 17361517854799724672
def w148 : Nat := 1085094865924982792
def w149 : Nat := 18446612716429770752
def w150 : Nat := 4294936712
def w151 : Nat := 14757395257687572608
def w152 : Nat := 17651002168381014016
def w153 : Nat := 18085043208003297440
def w154 : Nat := 11574532515718799520
def w155 : Nat := 18446683364346808520
def w156 : Nat := 17723342342549688400
def w157 : Nat := 723672160996559370
def w158 : Nat := 281470681763920
def w159 : Nat := 5787213829404155100
def w160 : Nat := 5787406993200271440
def w161 : Nat := 1085097077580475050
def w162 : Nat := 18446650249896304800
def w163 : Nat := 18446650246106647050
def w164 : Nat := 18446738554423931120
def w165 : Nat := 18446550907555410160
def w166 : Nat := 12587190071096773644
def w167 : Nat := 18446727515178967200
def w168 : Nat := 18446727513747312720
def w169 : Nat := 12297829381765628032
def w170 : Nat := 6148914690882814016
def w171 : Nat := 18085043208441215674
def w172 : Nat := 723401730536671882
def w173 : Nat := 18446727512568299520
def w174 : Nat := 723401730907218080
def w175 : Nat := 361700865453609040
def w176 : Nat := 225176545444032
def w177 : Nat := 9838263507864844536
def w178 : Nat := 578721384860518536
def w179 : Nat := 4919131755953583348
def w180 : Nat := 5714873654022784068
def w181 : Nat := 289360692430259268
def w182 : Nat := 18085043205476846090
def w183 : Nat := 17361376567555584240
def w184 : Nat := 4294945450
def w185 : Nat := 17361464872083148880
def w186 : Nat := 18446744069414646000
def w187 : Nat := 1085102595181816490
def w188 : Nat := 18446479155831767040
def w189 : Nat := 16927600444109941482
def w190 : Nat := 12297829383618359022
def w191 : Nat := 12297829380182385186
def w192 : Nat := 18446727512315658240
def w193 : Nat := 18446462603027804400
def w194 : Nat := 18446674533894048972
def w195 : Nat := 17506321826814554866
def w196 : Nat := 17072280789786094828
def w197 : Nat := 12153149036796881064
def w198 : Nat := 3617008641903833650
def w199 : Nat := 2459565876494606882
def w200 : Nat := 3472328296227680304
def w201 : Nat := 47851476196393130
def w202 : Nat := 18229723555195321596
def w203 : Nat := 13889242541288620160
def w204 : Nat := 4919281870686178508
def w205 : Nat := 14757320200119158920
def w206 : Nat := 71776849222369450
def w207 : Nat := 17216886076613765802
def w208 : Nat := 2459715994191571626
def w209 : Nat := 12297679264776069666
def w210 : Nat := 12297641735351828480
def w211 : Nat := 6148820867675914240
def w212 : Nat := 14757170082422194176
def w213 : Nat := 225176545447116
def w214 : Nat := 18446612718316158976
def w215 : Nat := 13513256877726675840
def w216 : Nat := 8594125124804834112
def w217 : Nat := 8594125125006950220
def w218 : Nat := 13513256877928791948
def w219 : Nat := 8594125125006163776
def w220 : Nat := 13513256877928005504
def w221 : Nat := 18393826782370332672
def w222 : Nat := 8608480567074246736
def w223 : Nat := 281470681772144
def w224 : Nat := 18446736346810740976
def w225 : Nat := 13455272147713831088
def w226 : Nat := 5208492444341520456
def w227 : Nat := 578721383849937996
def w228 : Nat := 9548902814626120836
def w229 : Nat := 14178673875117703296
def w230 : Nat := 14468034565324685376
def w231 : Nat := 289360693642955916
def w232 : Nat := 18446556423640862800
def w233 : Nat := 18446533246649879756
def w234 : Nat := 4919131754134538376
def w235 : Nat := 18446683364346806464
def w236 : Nat := 9838263504833102916
def w237 : Nat := 9847833801082831008
def w238 : Nat := 4923916900541415504
def w239 : Nat := 18432388630648517568
def w240 : Nat := 18446683364346792072
def w241 : Nat := 18446612720724708492
def w242 : Nat := 17940362863708270832
def w243 : Nat := 18413248040371552128
def w244 : Nat := 8574984534527868672
def w245 : Nat := 8608349214881021952
def w246 : Nat := 18394107449893257024
def w247 : Nat := 13474975696971415296
def w248 : Nat := 18446744070492536896
def w249 : Nat := 12297791853048791168
def w250 : Nat := 6148895926524395584
def w251 : Nat := 17940362859665948672
def w252 : Nat := 18446744073591650552
def w253 : Nat := 4177066232
def w254 : Nat := 506381209748635648
def w255 : Nat := 8102099355978170368
def w256 : Nat := 1085102592453249032
def w257 : Nat := 17868022690887037168
def w258 : Nat := 9259542125160231152
def w259 : Nat := 18446744073524278516
def w260 : Nat := 4109694196
def w261 : Nat := 795741901033570304
def w262 : Nat := 12731870416537124864
def w263 : Nat := 18446744072378953904
def w264 : Nat := 2964369584
def w265 : Nat := 5714873652877459456
def w266 : Nat := 17361641478174031936
def w267 : Nat := 1085102592385876996
def w268 : Nat := 9259542124553882828
def w269 : Nat := 17072280788506026144
def w270 : Nat := 11574427655372336364
def w271 : Nat := 6872316419364638800
def w272 : Nat := 6872316419617259520
def w273 : Nat := 3617008645272435450
def w274 : Nat := 18085043206150566450
def w275 : Nat := 723401732423088890
def w276 : Nat := 289360694720908492
def w277 : Nat := 14757395255599039492
def w278 : Nat := 18085043209519104000
def w279 : Nat := 18084767257870400250
def w280 : Nat := 14757395255666411528
def w281 : Nat := 578721386005843148
def w282 : Nat := 14902075601342564874
def w283 : Nat := 723401731681996494
def w284 : Nat := 17723342345328721920
def w285 : Nat := 18446655769181880320
def w286 : Nat := 15914838022018846800
def w287 : Nat := 12659530246663372800
def w288 : Nat := 17361553176863419050
def w289 : Nat := 88308569927920
def w290 : Nat := 17361652515162073770
def w291 : Nat := 18446556426335703120
def w292 : Nat := 187651163486970
def w293 : Nat := 1085279201373760170
def w294 : Nat := 275951648829680
def w295 : Nat := 16927600443402535104
def w296 : Nat := 12297917684137390320
def w297 : Nat := 12297829383652045040
def w298 : Nat := 4557430888445127210
def w299 : Nat := 17578661998288347810
def w300 : Nat := 18446479158695037450
def w301 : Nat := 17361641479959390890
def w302 : Nat := 868082075134872652
def w303 : Nat := 13889313184978093252
def w304 : Nat := 13889313185045465288
def w305 : Nat := 868082076212825228
def w306 : Nat := 13889313185618127594
def w307 : Nat := 868082076785487534
def w308 : Nat := 264916446149370
def w309 : Nat := 18446612720724724940
def w310 : Nat := 5497853134615874572
def w311 : Nat := 15408456814156628160
def w312 : Nat := 6727636072576846860
def w313 : Nat := 12297818345838735600
def w314 : Nat := 6149091298860134640
def w315 : Nat := 18157383380992961194
def w316 : Nat := 578721385433180842
def w317 : Nat := 868082078099242236
def w318 : Nat := 12153149036662136992
def w319 : Nat := 6076574518331068496
def w320 : Nat := 1085102595754478796
def w321 : Nat := 18446479159874027520
def w322 : Nat := 17216961135394876138
def w323 : Nat := 2459565876629350954
def w324 : Nat := 18446687779573186752
def w325 : Nat := 18446744069414628010
def w326 : Nat := 13889313181676863488
def w327 : Nat := 3233857728
def w328 : Nat := 12587190073825341102
def w329 : Nat := 11719107999768421026
def w330 : Nat := 868082073854803968
def w331 : Nat := 202116108
def w332 : Nat := 17216961134316923562
def w333 : Nat := 2459565878785256106
def w334 : Nat := 4294963440
def w335 : Nat := 12297829383820475130
def w336 : Nat := 12297829379778152970
def w337 : Nat := 12659530246579202730
def w338 : Nat := 11574427654260697770
def w339 : Nat := 18446479160126668800
def w340 : Nat := 17361641481138339840
def w341 : Nat := 1085102592571146240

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
def s0_d_2 : List (List Nat) := [[w9,w139,w1],[w5,w0,w195],[w5,w63,w0],[w5,w196,w1],[w124,w0,w1],[w197,w0,w1],[w198,w5,w1],[w30,w16,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w9,w5,w0,w1],[w5,w0,w139,w1],[w199,w5,w0,w1],[w31,w5,w0,w1],[w5,w0,w1,w24],[w30,w5,w0,w1],[w200,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w5,w0,w1]]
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
def s1_d_2 : List (List Nat) := [[w5,w0,w1]]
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
def s2_d_2 : List (List Nat) := [[w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 255020220199601034
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,128,256,512]
def s3_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_3 : List (List Nat) := [[w201,w0,w1,w4],[w5,w0,w202,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 4 [12816]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 4363454845517962
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,7,15,16,19],[0,5,6,9,11,13,14,20,23,24,27,31])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,128,32768,65536,524288]
def s4_QM : List Nat := [1,32,64,512,2048,8192,16384,1048576,8388608,16777216,134217728,2147483648]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 4095 5 12 4096 281543712968705 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [2016]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 16918030148870662856
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s5_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 211109453807616750
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,128,512]
def s6_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 12948046500200494
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 2870799090987770
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,4,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,4,[3,4,2,1],true),(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,2,4,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6,9,12,17],[2,8,11,14,16,21,22,25])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,512,4096,131072]
def s8_QM : List Nat := [4,256,2048,16384,65536,2097152,4194304,33554432]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 255 5 8 256 4311810305 1099511627775 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,2,0,3]]
def s8_d_4 : List (List Nat) := [[w30,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 1 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 1) (nx := s8_x_4) (decHints s8_P 6 [69682]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 17920020902292010
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,5,[0,3,2,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,3,5,15,16,18,20],[0,7,14,22,24,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,32768,65536,262144,1048576]
def s9_QM : List Nat := [1,128,16384,4194304,16777216,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 7 6 64 69810262081 4398046511103 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2272]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1799778463527868666
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,4,5,6,7,11,12],[0,2,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,2048,4096]
def s10_QM : List Nat := [1,4,256,512,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [36832]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 646276407923050744
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,64,128,2048]
def s11_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12304115384939773888
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[6,10,12,27,29],[2,4,19,26,28])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,1024,4096,134217728,536870912]
def s12_QM : List Nat := [4,16,524288,67108864,268435456]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 5 5 32 1082401 33554431 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9262367911107529354
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,17,25),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[3,4,2,1],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,7,9,31],[0,5,25,27,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,128,512,2147483648]
def s13_QM : List Nat := [1,32,33554432,134217728,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 4 6 64 266305 16777215 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 110339874523447688
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,128,256]
def s14_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 8191 3 13 8192 67117057 549755813887 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [53216]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 2852863307555498
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,17,21),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,3,5,7,9,13,17],[0,11,21,25])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,128,512,8192,131072]
def s15_QM : List Nat := [1,2048,2097152,33554432]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 7 4 16 17895697 268435455 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_4 : List (List Nat) := [[w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 16927600298081053384
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[3,6,9,17,29,30],[1,2,4,26,28])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,64,512,131072,536870912,1073741824]
def s16_QM : List Nat := [2,4,16,67108864,268435456]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 6 5 32 34636833 1073741823 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 110619296505855914
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,24,28),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,7,8,14,19,23,24],[0,6,17,18,21,25,26,27,28,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,128,256,16384,524288,8388608,16777216]
def s17_QM : List Nat := [1,64,131072,262144,2097152,33554432,67108864,134217728,268435456,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 7 10 1024 (ofL [1127000493261825,1]) (ofL [1152921504606846975,1023]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 : List (List Nat) := [[w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [135136]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 9262356915991249034
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,8,128,32768]
def s18_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12465028069888666876
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s19_QM : List Nat := [1,2,256,512,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 8867054473937034
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,4,[4,0,2,3],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (14355442858917939,3,[4,0,2],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (67555025218437360,5,[0,1,4],false) := mkSlice (w := 4) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (187647121205930,3,[3,2,1],true) := mkSlice (w := 1) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s20_B s10_B s10_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,4,[4,0,2,3],false),(17361641481138401520,6,[0,1,3,4],false),(9838263505978427528,3,[4,3,2],true),(281470681808895,4,[0,1,2,3],false),(14355442858917939,3,[4,0,2],false),(12297829382473034410,4,[4,3,2,1],true),(67555025218437360,5,[0,1,4],false),(187647121205930,3,[3,2,1],true),(14757395258967641292,5,[0,2,3,4],false),(71777214294589695,6,[0,1,4,2],false)]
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,3),(3,4,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(1,0,2)]),(7,[]),(8,[(2,0,3)]),(8,[]),(1,[]),(9,[]),(1,[(3,0,1)]),(1,[(0,0,3)]),(9,[(0,0,2)]),(1,[(1,0,3)]),(9,[(1,0,2)]),(1,[(2,0,3)]),(9,[(2,0,2)]),(1,[(3,0,3)]),(9,[(3,0,2)]),(1,[(0,1,3)]),(1,[(2,1,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,7,15,16,18,19,20],[0,2,4,5,6,9,11,13,14,21,22,23,24,26,27,28,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,128,32768,65536,262144,524288,1048576]
def s20_QM : List Nat := [1,4,16,32,64,512,2048,8192,16384,2097152,4194304,8388608,16777216,67108864,134217728,268435456,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 23 23 131071 8 17 131072 (ofL [2251816993685505,576465150383489280]) (ofL [1152921504606846975,1152921504606846975,65535]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[5,9,0,10,11,3,2,7,4,6,15,17,23,13,18,19],[8,14,16,24,25,26,27,28,29,1,12,20,21,22,30]]
def s20_d_4 : List (List Nat) := [[w5,w203,w125,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w204,w5,w1,w4,w2],[w5,w205,w1,w4,w2],[w5,w0,w125,w4,w2],[w206,w5,w0,w1,w2],[w0,w207,w1,w4,w2],[w208,w0,w1,w4,w2],[w209,w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 1) (nx := s20_x_4) (decHints s20_P 42 [13332387736024608434,7061810681821006177,322731129569317]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 7 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w9,w5,w0,w1,w4,w2],[w12,w5,w0,w1,w4,w2],[w210,w5,w0,w1,w4,w2],[w5,w0,w1,w4,w2,w41],[w58,w5,w0,w1,w4,w2],[w211,w5,w0,w1,w4,w2],[w5,w212,w0,w1,w4,w2],[w213,w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 7) (nx := s20_x_5) (decHints s20_P 242 [5936380257756123153,1157726512464920849,1226394187429032752,2670939312632178689,5764683850017092891,8863266608868174597,1159870583025033296,4630548155887953680,12831077840941251392,818370920777544496,521022325106490231,288446203409076480,2316175555461185541,3684267069258016699,6346153594215105564,4793004501540646914,9804637797014184209]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 8 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 8) (nx := s20_x_6) (decHints s20_P 24 [12365510470215078171,1423659880260291515,1983971]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 14415935334035632
def s21_R : List Nat := [0,1,2,3,4,5]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,20,28),(4,12,28),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (876173328588,5,[0,2,5],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (18446462603027742720,6,[2,0,1,3,5],false) := mkSlice (w := 16) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (224300372118528,5,[0,2,5],false) := mkSlice (w := 10) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (6148914691236517205,6,[5,3,2,4,1],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (12297829382473034410,6,[2,3,4,1,5],false) := mkSlice (w := 1) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (1095216660735,6,[2,0,5,1],false) := mkSlice (w := 0) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (17361641481138401520,5,[5,3,4,1,0],true) := mkSlice (w := 4) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (4294967295,5,[2,0,1,3,4],false) := mkSlice (w := 0) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (57421771435671756,6,[0,2,4,5],false) := mkSlice (w := 2) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (1085102592571150095,5,[5,0,3,1,4],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (18446744069414584320,5,[1,4,3,0,2],true) := mkSlice (w := 32) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (14699973487531969536,6,[0,2,4,5],false) := mkSlice (w := 10) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_12 : SliceProp true s21_R s21_T (71777214294589695,7,[2,0,4,5,1],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_13 : SliceProp true s21_R s21_T (18374966859414961920,8,[2,0,1,4,5],false) := mkSlice (w := 8) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_14 : SliceProp true s21_R s21_T (280375465148160,6,[2,0,5,1],false) := mkSlice (w := 8) s21_B s10_B s10_L (by decide +kernel)
def s21_Z : List SliceD := [(876173328588,5,[0,2,5],false),(18446462603027742720,6,[2,0,1,3,5],false),(224300372118528,5,[0,2,5],false),(6148914691236517205,6,[5,3,2,4,1],false),(12297829382473034410,6,[2,3,4,1,5],false),(1095216660735,6,[2,0,5,1],false),(17361641481138401520,5,[5,3,4,1,0],true),(4294967295,5,[2,0,1,3,4],false),(57421771435671756,6,[0,2,4,5],false),(1085102592571150095,5,[5,0,3,1,4],false),(18446744069414584320,5,[1,4,3,0,2],true),(14699973487531969536,6,[0,2,4,5],false),(71777214294589695,7,[2,0,4,5,1],false),(18374966859414961920,8,[2,0,1,4,5],false),(280375465148160,6,[2,0,5,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_14
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1),(1,3,2)]),(1,[(2,0,1),(1,5,4)]),(2,[(3,0,1),(1,3,2)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(0,[(0,0,2),(1,3,1)]),(4,[(1,0,4)]),(5,[(1,0,2),(0,4,1)]),(6,[(0,1,2)]),(1,[(2,1,4),(1,0,4)]),(0,[(1,0,1)]),(4,[(0,1,2),(1,5,3)]),(4,[(0,1,2)]),(7,[(0,3,4)]),(5,[(0,0,2),(3,4,1)]),(4,[(0,1,2),(1,0,4)]),(1,[(1,0,4)]),(5,[]),(5,[(0,1,2),(1,4,0)]),(0,[(1,1,2),(0,3,0)]),(8,[(2,1,3),(3,1,3)]),(2,[(1,1,2)]),(0,[(1,1,2)]),(4,[(2,0,4),(0,1,2)]),(8,[(0,1,3),(1,4,0)]),(3,[]),(8,[(3,0,1),(1,4,3)]),(9,[]),(10,[]),(7,[]),(8,[(3,0,1),(3,4,3)]),(0,[(3,0,1),(3,3,2)]),(8,[(1,1,3),(2,4,0)]),(0,[(3,0,1)]),(0,[]),(4,[(1,2,3)]),(1,[(2,0,1)]),(0,[(1,0,2)]),(1,[(1,1,4)]),(2,[]),(1,[]),(10,[(1,3,4)]),(4,[]),(8,[]),(11,[]),(6,[(3,0,4)]),(12,[]),(13,[]),(11,[(1,1,3)]),(8,[(1,1,3)]),(14,[(1,0,2)]),(5,[(1,0,2)]),(1,[(0,1,2)]),(11,[(3,0,1),(1,4,3)]),(2,[(3,0,1)]),(2,[(1,0,2)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(11,[(0,1,3),(1,4,0)]),(0,[(0,1,2),(1,3,0)]),(8,[(1,1,3),(0,4,0)]),(11,[(1,1,3),(0,4,0)]),(11,[(1,1,3),(2,4,0)]),(0,[(1,1,2),(2,3,0)]),(8,[(0,1,3),(3,4,0)]),(4,[(2,0,4)]),(6,[]),(8,[(0,0,3),(1,4,1)]),(8,[(0,0,3),(3,4,1)]),(0,[(0,0,2),(3,3,1)]),(1,[(3,1,2)]),(11,[(0,0,3),(1,4,1)]),(11,[(0,1,3),(3,4,0)]),(0,[(0,1,2),(3,3,0)]),(3,[(2,1,4)]),(3,[(0,1,3)]),(1,[(0,0,1)]),(0,[(0,0,1)]),(5,[(2,0,1)]),(5,[(3,0,1)]),(5,[(0,0,1)]),(1,[(2,1,4)]),(2,[(1,0,1)]),(11,[(1,0,1)]),(1,[(2,0,4)]),(4,[(2,1,3)]),(5,[(1,0,2),(2,4,1)]),(13,[(2,0,1),(1,5,4)]),(5,[(2,0,1),(1,4,2)]),(13,[(2,0,1),(3,5,4)]),(5,[(2,0,1),(3,4,2)]),(0,[(2,0,2)]),(5,[(0,1,2)]),(5,[(1,1,2)]),(5,[(2,1,2)]),(5,[(0,1,2),(3,4,0)]),(5,[(0,0,2),(1,4,1)]),(13,[(0,1,4),(1,5,0)]),(13,[(0,1,4),(3,5,0)]),(8,[(2,0,3)]),(3,[(1,1,4)]),(0,[(3,0,2)]),(2,[(3,0,2)]),(0,[(2,1,2)]),(11,[(2,1,3),(3,1,3)]),(8,[(3,1,3)]),(8,[(2,1,3)]),(13,[(1,0,4),(0,5,1)]),(13,[(1,0,4),(2,5,1)]),(13,[(0,0,4),(1,5,1)]),(13,[(0,0,4),(3,5,1)]),(13,[(1,0,4),(0,5,2)]),(1,[(3,2,3)]),(0,[(0,1,2)]),(5,[(2,0,2)]),(5,[(0,0,2)]),(14,[(1,0,2),(0,4,1)]),(13,[(1,0,4),(2,5,3)]),(2,[(3,1,2)]),(0,[(3,1,2)]),(8,[(1,0,1)]),(8,[(3,0,1)]),(8,[(1,0,3)]),(8,[(3,0,3)]),(13,[(0,0,4)]),(8,[(0,1,3)]),(13,[(1,0,4)]),(13,[(2,0,4)]),(13,[(3,0,4)]),(5,[(3,0,2)]),(11,[(0,1,3)]),(11,[(2,1,3)]),(11,[(3,1,3)]),(8,[(2,0,1)]),(8,[(0,0,1)]),(8,[(0,0,3)]),(11,[(0,0,1)]),(13,[(0,0,1),(1,5,4)]),(13,[(0,0,1),(3,5,4)]),(13,[(0,0,1),(1,0,1)]),(13,[(3,1,4),(0,0,1)]),(13,[(0,0,1)]),(13,[(2,1,4),(1,0,1)]),(13,[(1,0,1)]),(5,[(1,0,1)]),(13,[(1,0,1),(0,5,2)]),(13,[(1,0,1),(1,0,4)]),(13,[(2,0,4),(1,0,1)]),(13,[(1,0,1),(0,5,4)]),(13,[(1,0,1),(2,5,4)]),(11,[(2,0,1)]),(13,[(3,0,1),(1,5,4)]),(8,[(2,0,1),(1,4,3)]),(13,[(3,0,1),(3,5,4)]),(8,[(2,0,1),(3,4,3)]),(13,[(3,0,1),(2,0,1)]),(13,[(3,0,1),(1,1,4)]),(13,[(3,0,1)]),(11,[(3,0,1)]),(13,[(2,0,1),(0,1,4)]),(13,[(2,0,1)]),(13,[(2,0,1),(1,0,4)]),(13,[(2,0,4),(2,0,1)]),(14,[]),(5,[(3,1,2)]),(11,[(0,0,3)]),(13,[(0,1,4),(1,1,4)]),(13,[(0,1,4)]),(13,[(0,1,4),(1,0,4)]),(13,[(3,0,4),(0,1,4)]),(13,[(1,1,4)]),(11,[(1,0,3)]),(8,[(1,0,3),(0,4,1)]),(13,[(1,1,4),(0,5,0)]),(8,[(1,0,3),(2,4,1)]),(13,[(1,1,4),(2,5,0)]),(11,[(2,0,3)]),(13,[(2,1,4),(1,5,0)]),(13,[(2,1,4),(3,5,0)]),(13,[(2,1,4),(3,1,4)]),(13,[(2,1,4)]),(13,[(2,1,4),(1,0,4)]),(13,[(2,1,4),(3,0,4)]),(11,[(3,0,3)]),(13,[(3,1,4),(1,5,0)]),(13,[(3,1,4),(3,5,0)]),(13,[(3,1,4)]),(13,[(2,0,4),(0,0,4)]),(13,[(3,0,4),(0,0,4)]),(13,[(0,0,4),(1,0,4)]),(13,[(2,0,4),(1,0,4)]),(13,[(3,0,4),(1,0,4)]),(13,[(2,0,4),(3,0,4)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,7,12,13,15,20,21,23,31,33,34,37,40,41,42,44,45,48,49,52],[1,2,3,6,8,9,10,14,16,17,22,27,28,29,30,35,38,39,43,46,47,50,51,54,55,56,57,58,60,61,63])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,128,4096,8192,32768,1048576,2097152,8388608,2147483648,8589934592,17179869184,137438953472,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,281474976710656,562949953421312,4503599627370496]
def s21_QM : List Nat := [2,4,8,64,256,512,1024,16384,65536,131072,4194304,134217728,268435456,536870912,1073741824,34359738368,274877906944,549755813888,8796093022208,70368744177664,140737488355328,1125899906842624,2251799813685248,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,9223372036854775808]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 193 193 2147483647 20 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1048575]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[42,25,43,17,66,34,27,40,29,28,46,49,47,22,106,12],[3,105,125,75,51,6,44,99,74,134,120,121,135,60,122,133],[123,32,4,8,65,64,24,85,103,67,68,114,48,16,127,128],[26,13,115,30,91,33,37,80,107,108,45,89,94,87,113,119],[77,92,78,79,84,93,124,126,41,129,56,57,0,7,163,10],[86,98,109,110,111,19,97,164,258,101,141,144,160,167,186,250],[39,63,88,143,157,170,180,14,18,21,193,198,205,210,213,214],[233,20,35,50,194,204,206,207,211,52,76,81,90,95,96,195],[197,5,209,212,215,234,298,356,389,457,459,117,199,200,203,216],[218,222,224,229,235,245,251,257,262,61,62,275,276,286,335,355],[359,365,366,386,395,476,477,196,202,220,221,226,227,230,231,236],[240,249,252,261,274,279,285,316,323,326,350,358,367,380,383,387],[390,394,419,420,438,447,448,464,1,201,217,219,223,225,238,241],[248,253,260,263,269,277,287,288,290,293,295,299,302,306,307,309],[315,319,320,324,332,334,338,339,340,349,357,371,375,376,378,385],[392,393,396,399,400,402,405,410,411,413,427,433,435,437,440,444],[446,450,451,460,470,478,484,489,490,501,502]]
def s21_d_3 : List (List Nat) := [[w18,w47,w37,w6],[w0,w26,w37,w22],[w140,w27,w5,w0],[w140,w33,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 4 = s21_d_3.length := rfl
def s21_d_4_0 : List (List Nat) := [[w69,w1,w4,w25,w54],[w0,w1,w4,w214,w54],[w141,w0,w1,w4,w54],[w59,w69,w1,w4,w2],[w46,w8,w4,w25,w3],[w46,w0,w4,w126,w3],[w142,w0,w4,w25,w55],[w65,w68,w4,w2,w3],[w88,w0,w1,w37,w3],[w31,w47,w1,w37,w3],[w0,w1,w89,w37,w3],[w47,w52,w4,w2,w6],[w10,w52,w24,w2,w6],[w0,w1,w90,w37,w3],[w18,w47,w34,w2,w6],[w18,w47,w1,w37,w3],[w18,w0,w24,w37,w6],[w5,w47,w37,w3,w6],[w11,w5,w47,w37,w3],[w30,w0,w1,w37,w22],[w0,w26,w34,w2,w22],[w10,w0,w26,w2,w22],[w0,w26,w7,w2,w22],[w43,w0,w26,w2,w22],[w17,w0,w1,w37,w22],[w51,w19,w28,w4,w2],[w5,w28,w0,w37,w6],[w27,w5,w28,w0,w37],[w16,w0,w26,w37,w3],[w18,w56,w0,w1,w41],[w56,w5,w0,w1,w79],[w5,w68,w1,w37,w3],[w0,w26,w37,w3,w32],[w5,w68,w26,w37,w3],[w51,w27,w20,w4,w2],[w27,w5,w0,w37,w6],[w14,w51,w27,w5,w4],[w56,w27,w5,w0,w2],[w14,w74,w27,w5,w0],[w91,w0,w1,w37,w3],[w110,w5,w0,w7,w6],[w99,w19,w23,w4,w2],[w80,w20,w21,w4,w2],[w14,w80,w5,w21,w4],[w215,w8,w1,w2,w3],[w216,w8,w1,w2,w3],[w11,w0,w35,w37,w3],[w0,w35,w37,w3,w6],[w33,w13,w0,w1,w37],[w33,w0,w1,w37,w6],[w56,w33,w0,w1,w2],[w49,w5,w0,w1,w37],[w49,w5,w0,w37,w3],[w19,w8,w1,w37,w3],[w19,w8,w1,w111,w3],[w19,w0,w1,w127,w3],[w20,w8,w1,w37,w3],[w20,w8,w1,w111,w3],[w20,w0,w1,w127,w3],[w5,w8,w1,w127,w3],[w217,w8,w1,w2,w3],[w39,w8,w1,w37,w3],[w218,w8,w1,w2,w3],[w44,w8,w1,w37,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_0 : LevelN true s21_T 4 s21_d_4_0 := levelStep_fast (nl := 4) (nx := s21_x_3) (decHints s21_P 6 [14336170437857373999]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_1 : List (List Nat) := [[w46,w8,w4,w128,w3],[w219,w8,w1,w2,w3],[w39,w8,w1,w111,w3],[w220,w8,w1,w2,w3],[w39,w1,w143,w2,w3],[w44,w8,w1,w221,w3],[w44,w8,w1,w111,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_1 : LevelN true s21_T 4 s21_d_4_1 := levelStep_fast (nl := 4) (nx := s21_x_3) (decHints s21_P 0 []) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4 : List (List Nat) := (s21_d_4_0 ++ s21_d_4_1)
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := (LevelN_append s21_l_4_0 s21_l_4_1)
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 71 = s21_d_4.length := by decide +kernel
def s21_d_5_0 : List (List Nat) := [[w0,w70,w64,w4,w2,w3],[w46,w5,w8,w4,w2,w3],[w0,w1,w4,w25,w3,w22],[w0,w1,w4,w25,w22],[w16,w0,w4,w25,w3,w6],[w11,w16,w0,w4,w25,w3],[w0,w70,w1,w4,w25,w3],[w5,w8,w1,w4,w25,w3],[w5,w0,w1,w4,w126,w3],[w66,w0,w1,w4,w2,w22],[w11,w16,w66,w0,w4,w2],[w9,w65,w1,w4,w2,w3],[w12,w59,w1,w4,w2,w3],[w14,w12,w9,w1,w4,w3],[w9,w69,w1,w4,w2,w3],[w222,w0,w1,w4,w2,w22],[w9,w69,w1,w4,w2,w22],[w9,w28,w0,w4,w2,w6],[w9,w144,w1,w4,w2,w3],[w145,w5,w0,w1,w4,w3],[w0,w1,w64,w4,w2,w54],[w11,w0,w64,w4,w2,w55],[w0,w129,w64,w4,w2,w3],[w9,w8,w64,w4,w2,w3],[w46,w0,w1,w4,w25,w54],[w0,w1,w4,w25,w3,w54],[w66,w0,w1,w4,w2,w54],[w0,w1,w4,w25,w54],[w59,w0,w1,w4,w2,w54],[w9,w69,w1,w4,w2,w54],[w223,w9,w0,w1,w4,w54],[w146,w0,w1,w4,w25,w3],[w46,w92,w0,w1,w4,w25],[w9,w92,w0,w4,w2,w6],[w46,w0,w147,w4,w25,w3],[w148,w46,w0,w4,w25,w3],[w46,w0,w4,w25,w3,w6],[w11,w46,w0,w4,w25,w3],[w11,w46,w66,w0,w4,w2],[w46,w9,w8,w4,w2,w3],[w0,w15,w1,w4,w25,w55],[w11,w0,w1,w4,w25,w55],[w0,w129,w1,w4,w25,w3],[w0,w1,w4,w149,w25,w55],[w150,w0,w1,w4,w25,w55],[w0,w1,w81,w4,w25,w3],[w59,w0,w1,w4,w25,w3],[w9,w8,w1,w4,w25,w3],[w9,w0,w1,w4,w126,w3],[w130,w0,w1,w4,w25,w3],[w9,w0,w4,w25,w224,w3],[w142,w9,w0,w4,w25,w3],[w11,w0,w81,w4,w2,w3],[w0,w81,w4,w2,w3,w6],[w59,w0,w15,w1,w4,w2],[w49,w9,w0,w1,w4,w2],[w49,w9,w0,w4,w2,w3],[w39,w8,w1,w4,w2,w3],[w14,w39,w0,w1,w4,w3],[w59,w8,w1,w4,w2,w3],[w14,w59,w0,w1,w4,w3],[w11,w59,w0,w1,w4,w2],[w44,w59,w1,w4,w2,w3],[w141,w59,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 71) (nx := s21_x_4) (decHints s21_P 32 [17506020753465729311,16073894630618427679,18189833236070527488,17676447510010032114,17676447212361830147,1213152535924483]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_1 : List (List Nat) := [[w14,w9,w8,w1,w4,w3],[w44,w8,w1,w4,w2,w3],[w9,w145,w0,w1,w4,w3],[w63,w0,w26,w4,w2,w3],[w13,w17,w63,w0,w4,w2],[w0,w1,w82,w4,w2,w60],[w5,w53,w8,w1,w4,w2],[w14,w5,w53,w0,w1,w4],[w12,w151,w1,w4,w2,w3],[w12,w68,w1,w4,w2,w3],[w225,w0,w26,w4,w2,w3],[w12,w68,w26,w4,w2,w3],[w12,w27,w0,w4,w2,w6],[w13,w0,w71,w4,w2,w60],[w0,w1,w152,w4,w2,w60],[w63,w0,w75,w4,w2,w3],[w13,w63,w53,w0,w4,w2],[w0,w75,w4,w2,w3,w60],[w12,w8,w1,w4,w2,w60],[w14,w12,w0,w1,w4,w60],[w65,w0,w75,w4,w2,w3],[w12,w68,w75,w4,w2,w3],[w100,w12,w0,w4,w2,w6],[w12,w53,w8,w1,w4,w2],[w14,w12,w53,w0,w1,w4],[w13,w0,w1,w93,w4,w2],[w0,w1,w93,w4,w2,w6],[w49,w12,w0,w1,w4,w2],[w65,w0,w15,w4,w2,w3],[w49,w12,w0,w4,w2,w3],[w14,w44,w0,w1,w4,w3],[w65,w8,w1,w4,w2,w3],[w13,w65,w0,w4,w2,w3],[w14,w65,w0,w1,w4,w3],[w39,w65,w1,w4,w2,w3],[w14,w12,w8,w1,w4,w3],[w226,w0,w1,w4,w2,w3],[w101,w47,w1,w4,w2,w3],[w227,w0,w1,w4,w2,w3],[w101,w94,w1,w4,w2,w3],[w0,w1,w95,w4,w2,w72],[w0,w1,w153,w4,w2,w3],[w0,w1,w7,w41,w3,w72],[w228,w0,w1,w4,w2,w3],[w88,w0,w1,w34,w2,w3],[w10,w88,w0,w1,w2,w3],[w88,w0,w1,w7,w2,w3],[w43,w88,w0,w1,w2,w3],[w31,w47,w1,w34,w2,w3],[w31,w0,w1,w7,w79,w3],[w229,w0,w1,w4,w2,w3],[w0,w1,w89,w34,w2,w3],[w10,w0,w1,w89,w2,w3],[w0,w1,w89,w7,w2,w3],[w43,w0,w1,w89,w2,w3],[w154,w5,w0,w1,w7,w3],[w230,w0,w1,w4,w2,w3],[w47,w52,w1,w4,w2,w3],[w10,w52,w1,w24,w2,w3],[w52,w0,w24,w4,w2,w6],[w231,w0,w1,w4,w2,w3],[w0,w1,w90,w34,w2,w3],[w10,w0,w1,w90,w2,w3],[w0,w1,w90,w7,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 71) (nx := s21_x_4) (decHints s21_P 14 [8063961350636171871,17383793352348803581,3018932131]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_2 : List (List Nat) := [[w43,w0,w1,w90,w2,w3],[w18,w47,w1,w34,w2,w3],[w18,w47,w0,w4,w2,w6],[w18,w10,w0,w24,w2,w6],[w18,w0,w24,w34,w2,w6],[w18,w0,w24,w7,w2,w6],[w18,w43,w0,w24,w2,w6],[w5,w47,w1,w34,w155,w3],[w5,w47,w23,w4,w2,w6],[w5,w47,w34,w2,w3,w6],[w11,w5,w47,w34,w2,w3],[w76,w83,w1,w4,w2,w3],[w83,w0,w1,w4,w2,w22],[w83,w84,w1,w4,w2,w3],[w0,w1,w156,w4,w2,w3],[w0,w1,w82,w4,w2,w22],[w0,w1,w156,w4,w2,w22],[w30,w0,w1,w34,w2,w22],[w30,w10,w0,w1,w2,w22],[w30,w0,w1,w7,w2,w22],[w43,w30,w0,w1,w2,w22],[w157,w5,w0,w1,w7,w3],[w77,w76,w1,w4,w2,w3],[w76,w0,w26,w4,w2,w3],[w0,w1,w4,w2,w131,w22],[w77,w0,w1,w4,w2,w22],[w0,w26,w4,w2,w22],[w17,w0,w1,w34,w2,w22],[w10,w17,w0,w1,w2,w22],[w17,w0,w1,w7,w2,w22],[w43,w17,w0,w1,w2,w22],[w10,w5,w69,w1,w2,w3],[w42,w5,w0,w1,w7,w22],[w0,w1,w4,w2,w232,w22],[w10,w5,w69,w1,w2,w22],[w5,w0,w1,w7,w29,w22],[w158,w5,w0,w1,w7,w22],[w132,w5,w0,w4,w2,w6],[w10,w5,w28,w0,w2,w6],[w5,w28,w0,w1,w4,w48],[w5,w28,w8,w1,w4,w2],[w14,w5,w28,w0,w1,w4],[w19,w28,w0,w4,w2,w6],[w5,w28,w0,w34,w2,w6],[w5,w28,w8,w4,w2,w6],[w51,w5,w28,w4,w2,w6],[w5,w28,w0,w7,w2,w6],[w43,w5,w28,w0,w2,w6],[w5,w28,w0,w57,w2,w6],[w74,w5,w28,w0,w2,w6],[w5,w28,w0,w4,w61,w6],[w14,w5,w28,w0,w4,w6],[w5,w28,w0,w1,w4,w233],[w27,w5,w28,w0,w34,w2],[w10,w27,w5,w28,w0,w2],[w27,w5,w28,w0,w7,w2],[w43,w27,w5,w28,w0,w2],[w5,w28,w0,w1,w7,w29],[w16,w0,w26,w34,w2,w3],[w10,w16,w0,w26,w2,w3],[w16,w0,w26,w7,w2,w3],[w43,w16,w0,w26,w2,w3],[w159,w5,w0,w4,w2,w6],[w51,w5,w133,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_2 : LevelN true s21_T 5 s21_d_5_2 := levelStep_fast (nl := 71) (nx := s21_x_4) (decHints s21_P 37 [10380227864867765311,62897546545331263,17455886163530170873,5711676207984562131,10733274150396184057,717584230632521103,17600057393396774239,286612]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_3 : List (List Nat) := [[w16,w19,w8,w4,w2,w3],[w51,w16,w19,w4,w2,w3],[w16,w19,w0,w57,w2,w3],[w74,w16,w19,w0,w2,w3],[w16,w19,w0,w4,w61,w3],[w14,w16,w19,w0,w4,w3],[w160,w5,w0,w1,w7,w3],[w16,w5,w0,w112,w7,w3],[w0,w78,w1,w7,w41,w3],[w18,w113,w0,w1,w7,w3],[w18,w0,w1,w7,w41,w6],[w18,w13,w0,w1,w7,w41],[w161,w5,w0,w1,w7,w3],[w5,w8,w1,w7,w41,w3],[w56,w5,w0,w1,w41,w3],[w5,w0,w1,w7,w79,w6],[w5,w0,w1,w7,w162,w3],[w5,w0,w1,w7,w163,w3],[w5,w0,w7,w164,w3],[w234,w0,w1,w4,w2,w3],[w77,w84,w1,w4,w2,w3],[w0,w70,w26,w4,w2,w3],[w5,w0,w26,w4,w36,w3],[w5,w68,w1,w34,w2,w3],[w0,w26,w34,w2,w3,w32],[w10,w0,w26,w2,w3,w32],[w84,w0,w26,w4,w2,w3],[w0,w153,w26,w4,w2,w3],[w0,w26,w7,w2,w3,w32],[w43,w0,w26,w2,w3,w32],[w5,w0,w26,w4,w235,w3],[w5,w68,w26,w34,w2,w3],[w5,w0,w26,w4,w48,w3],[w134,w5,w0,w4,w2,w6],[w10,w27,w5,w0,w2,w6],[w27,w5,w0,w7,w29,w3],[w27,w5,w8,w4,w2,w3],[w14,w27,w5,w0,w4,w3],[w27,w20,w0,w4,w2,w6],[w27,w5,w0,w34,w2,w6],[w27,w5,w8,w4,w2,w6],[w51,w27,w5,w4,w2,w6],[w27,w5,w0,w7,w2,w6],[w43,w27,w5,w0,w2,w6],[w27,w5,w0,w57,w2,w6],[w74,w27,w5,w0,w2,w6],[w27,w5,w0,w4,w61,w6],[w14,w27,w5,w0,w4,w6],[w27,w5,w0,w7,w165,w3],[w27,w5,w0,w4,w48,w3],[w236,w0,w1,w4,w2,w3],[w91,w0,w1,w34,w2,w3],[w10,w91,w0,w1,w2,w3],[w91,w0,w1,w7,w2,w3],[w43,w91,w0,w1,w2,w3],[w17,w5,w0,w4,w36,w6],[w5,w166,w0,w4,w2,w6],[w110,w5,w0,w4,w2,w6],[w110,w5,w0,w1,w7,w3],[w17,w5,w0,w7,w29,w6],[w51,w135,w5,w1,w4,w2],[w20,w17,w8,w1,w4,w2],[w51,w20,w17,w1,w4,w2],[w20,w17,w0,w1,w57,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_3 : LevelN true s21_T 5 s21_d_5_3 := levelStep_fast (nl := 71) (nx := s21_x_4) (decHints s21_P 43 [13560140303772726623,17410746793277263348,3310161057528147981,17786642135178503411,17482821960328884068,9651635449649790727,16203731524191253119,6754303671686136]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_4 : List (List Nat) := [[w74,w20,w17,w0,w1,w2],[w20,w17,w0,w1,w4,w61],[w14,w20,w17,w0,w1,w4],[w14,w51,w17,w5,w1,w4],[w56,w17,w5,w0,w1,w2],[w14,w74,w17,w5,w0,w1],[w5,w0,w1,w7,w167,w3],[w94,w52,w1,w4,w2,w3],[w10,w38,w52,w1,w2,w3],[w5,w21,w52,w4,w2,w6],[w10,w5,w52,w1,w2,w6],[w13,w10,w5,w52,w1,w2],[w0,w78,w73,w4,w2,w3],[w18,w5,w0,w4,w36,w6],[w5,w0,w1,w7,w168,w3],[w18,w5,w0,w7,w29,w6],[w18,w56,w5,w0,w1,w2],[w5,w0,w73,w4,w36,w3],[w85,w5,w0,w7,w29,w3],[w169,w0,w1,w4,w36,w3],[w170,w0,w1,w4,w36,w3],[w5,w8,w1,w4,w36,w3],[w5,w21,w23,w4,w36,w6],[w19,w0,w1,w4,w36,w3],[w20,w0,w1,w4,w36,w3],[w19,w0,w4,w36,w3,w6],[w20,w0,w4,w36,w3,w6],[w5,w8,w4,w36,w3,w6],[w19,w21,w23,w4,w2,w6],[w20,w21,w23,w4,w2,w6],[w99,w5,w23,w4,w2,w6],[w80,w5,w21,w4,w2,w6],[w14,w5,w21,w23,w4,w6],[w99,w19,w0,w4,w2,w3],[w99,w5,w8,w4,w2,w3],[w11,w10,w0,w35,w2,w3],[w10,w0,w35,w2,w3,w6],[w33,w13,w10,w0,w1,w2],[w33,w10,w0,w1,w2,w6],[w49,w10,w5,w0,w1,w2],[w49,w10,w5,w0,w2,w3],[w19,w0,w86,w1,w2,w3],[w20,w0,w86,w1,w2,w3],[w14,w5,w0,w86,w1,w3],[w237,w0,w86,w1,w2,w3],[w238,w0,w86,w1,w2,w3],[w10,w19,w8,w1,w2,w3],[w14,w10,w19,w0,w1,w3],[w10,w20,w8,w1,w2,w3],[w14,w10,w20,w0,w1,w3],[w14,w10,w5,w8,w1,w3],[w5,w8,w1,w239,w2,w3],[w10,w39,w8,w1,w2,w3],[w10,w44,w8,w1,w2,w3],[w80,w20,w0,w1,w4,w2],[w80,w5,w8,w1,w4,w2],[w14,w80,w5,w0,w1,w4],[w0,w1,w171,w4,w48,w3],[w172,w0,w1,w4,w48,w3],[w0,w1,w35,w4,w48,w3],[w33,w0,w1,w4,w48,w3],[w0,w1,w35,w7,w29,w3],[w33,w0,w1,w7,w29,w3],[w11,w5,w0,w7,w173,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_4 : LevelN true s21_T 5 s21_d_5_4 := levelStep_fast (nl := 71) (nx := s21_x_4) (decHints s21_P 24 [16074460546785081439,17969262432407124224,9171569919122620324,11519660233019351796,124304750515699]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_5 : List (List Nat) := [[w67,w96,w1,w4,w2,w3],[w11,w96,w0,w4,w2,w3],[w11,w0,w35,w34,w2,w3],[w11,w0,w35,w7,w2,w3],[w11,w43,w0,w35,w2,w3],[w0,w1,w35,w7,w97,w3],[w96,w0,w1,w4,w240,w3],[w96,w0,w4,w2,w3,w6],[w8,w1,w35,w4,w2,w3],[w14,w0,w1,w35,w4,w3],[w0,w35,w34,w2,w3,w6],[w0,w35,w7,w2,w3,w6],[w43,w0,w35,w2,w3,w6],[w67,w102,w1,w4,w2,w3],[w13,w102,w0,w1,w4,w2],[w33,w0,w1,w7,w97,w3],[w33,w13,w0,w1,w34,w2],[w33,w13,w0,w1,w7,w2],[w43,w33,w13,w0,w1,w2],[w102,w0,w1,w4,w2,w6],[w33,w8,w1,w4,w2,w3],[w14,w33,w0,w1,w4,w3],[w33,w0,w1,w34,w2,w6],[w33,w0,w1,w7,w2,w6],[w43,w33,w0,w1,w2,w6],[w174,w49,w0,w1,w4,w2],[w175,w49,w0,w1,w4,w2],[w49,w5,w0,w1,w34,w2],[w49,w5,w0,w1,w7,w2],[w43,w49,w5,w0,w1,w2],[w56,w5,w0,w15,w1,w2],[w174,w49,w0,w4,w2,w3],[w175,w49,w0,w4,w2,w3],[w49,w5,w0,w34,w2,w3],[w49,w5,w0,w7,w2,w3],[w43,w49,w5,w0,w2,w3],[w114,w8,w1,w4,w2,w3],[w14,w114,w0,w1,w4,w3],[w19,w8,w1,w34,w2,w3],[w19,w8,w1,w103,w2,w3],[w87,w19,w8,w1,w2,w3],[w19,w8,w1,w7,w2,w3],[w43,w19,w8,w1,w2,w3],[w56,w19,w0,w1,w2,w3],[w14,w19,w0,w1,w7,w3],[w14,w43,w19,w0,w1,w3],[w14,w19,w0,w1,w136,w3],[w14,w19,w0,w1,w115,w3],[w14,w19,w0,w1,w34,w3],[w42,w19,w0,w1,w7,w3],[w104,w8,w1,w4,w2,w3],[w14,w104,w0,w1,w4,w3],[w20,w8,w1,w34,w2,w3],[w20,w8,w1,w103,w2,w3],[w87,w20,w8,w1,w2,w3],[w20,w8,w1,w7,w2,w3],[w43,w20,w8,w1,w2,w3],[w56,w20,w0,w1,w2,w3],[w14,w20,w0,w1,w7,w3],[w14,w43,w20,w0,w1,w3],[w14,w20,w0,w1,w136,w3],[w14,w20,w0,w1,w115,w3],[w14,w20,w0,w1,w34,w3],[w104,w0,w1,w4,w241,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_5 : LevelN true s21_T 5 s21_d_5_5 := levelStep_fast (nl := 71) (nx := s21_x_4) (decHints s21_P 15 [3390635059693215967,17577794876256547039,11496703646724317093,781485828085]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_6 : List (List Nat) := [[w42,w20,w0,w1,w7,w3],[w14,w5,w8,w1,w34,w3],[w39,w8,w1,w34,w2,w3],[w44,w8,w1,w34,w2,w3],[w39,w8,w1,w57,w2,w3],[w74,w39,w8,w1,w2,w3],[w39,w8,w1,w4,w61,w3],[w14,w39,w8,w1,w4,w3],[w44,w8,w1,w57,w2,w3],[w74,w44,w8,w1,w2,w3],[w44,w8,w1,w4,w61,w3],[w14,w44,w8,w1,w4,w3],[w14,w87,w5,w8,w1,w3],[w56,w5,w8,w1,w2,w3],[w14,w5,w8,w1,w7,w3],[w14,w43,w5,w8,w1,w3],[w14,w5,w8,w1,w136,w3],[w14,w5,w8,w1,w115,w3],[w14,w5,w8,w1,w103,w3],[w5,w8,w1,w4,w128,w3],[w44,w39,w1,w4,w2,w3],[w39,w8,w242,w4,w2,w3],[w46,w39,w8,w4,w2,w3],[w39,w8,w1,w243,w2,w3],[w244,w39,w8,w1,w2,w3],[w39,w8,w1,w4,w128,w3],[w245,w39,w8,w1,w4,w3],[w39,w8,w1,w103,w2,w3],[w87,w39,w8,w1,w2,w3],[w39,w8,w1,w7,w2,w3],[w43,w39,w8,w1,w2,w3],[w44,w8,w1,w246,w2,w3],[w44,w247,w8,w1,w2,w3],[w44,w8,w1,w4,w2,w248],[w44,w53,w8,w1,w4,w2],[w44,w8,w1,w103,w2,w3],[w87,w44,w8,w1,w2,w3],[w44,w8,w1,w7,w2,w3],[w43,w44,w8,w1,w2,w3],[w249,w8,w1,w4,w2,w3],[w250,w8,w1,w4,w2,w3],[w176,w5,w8,w1,w7,w3],[w5,w8,w1,w143,w2,w3],[w42,w5,w8,w1,w7,w3],[w11,w56,w5,w0,w1,w2],[w42,w56,w5,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_6 : LevelN true s21_T 5 s21_d_5_6 := levelStep_fast (nl := 71) (nx := s21_x_4) (decHints s21_P 20 [18378625964862732159,18185471466617700831,15418213486047649745,10100316110534080415]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5 : List (List Nat) := ((s21_d_5_0 ++ (s21_d_5_1 ++ s21_d_5_2)) ++ ((s21_d_5_3 ++ s21_d_5_4) ++ (s21_d_5_5 ++ s21_d_5_6)))
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append (LevelN_append s21_l_5_0 (LevelN_append s21_l_5_1 s21_l_5_2)) (LevelN_append (LevelN_append s21_l_5_3 s21_l_5_4) (LevelN_append s21_l_5_5 s21_l_5_6)))
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 430 = s21_d_5.length := by decide +kernel
def s21_d_6_0 : List (List Nat) := [[w0,w1,w64,w4,w2,w3,w32],[w11,w5,w0,w64,w4,w2,w3],[w5,w0,w1,w4,w2,w54],[w92,w5,w0,w1,w4,w2],[w38,w46,w0,w1,w4,w2,w3],[w46,w5,w0,w4,w2,w3,w6],[w16,w0,w1,w4,w25,w3],[w0,w1,w4,w25,w3,w32],[w5,w0,w15,w1,w4,w25,w3],[w5,w0,w1,w4,w25,w3,w6],[w11,w5,w0,w1,w4,w25,w3],[w13,w5,w0,w1,w4,w25,w3],[w0,w1,w24,w4,w2,w3,w55],[w5,w0,w15,w1,w4,w2,w55],[w16,w66,w0,w1,w4,w2,w3],[w11,w66,w5,w0,w1,w4,w2],[w12,w9,w15,w1,w4,w2,w3],[w12,w9,w1,w4,w2,w3,w6],[w11,w12,w9,w1,w4,w2,w3],[w13,w12,w9,w1,w4,w2,w3],[w9,w0,w24,w4,w2,w3,w6],[w11,w9,w0,w24,w4,w2,w3],[w9,w0,w1,w95,w4,w2,w3],[w116,w9,w0,w1,w4,w2,w3],[w9,w0,w1,w4,w2,w3,w22],[w9,w0,w1,w4,w2,w22],[w9,w28,w0,w1,w4,w2,w3],[w9,w28,w0,w1,w4,w2],[w16,w9,w0,w4,w2,w3,w6],[w11,w16,w9,w0,w4,w2,w3],[w9,w0,w70,w1,w4,w2,w3],[w117,w9,w0,w1,w4,w2,w3],[w9,w0,w1,w73,w4,w2,w3],[w9,w85,w0,w1,w4,w2,w3],[w5,w0,w1,w81,w4,w2,w3],[w59,w5,w0,w1,w4,w2,w3],[w9,w5,w8,w1,w4,w2,w3],[w14,w9,w5,w0,w1,w4,w3],[w177,w5,w0,w1,w4,w2,w3],[w130,w5,w0,w1,w4,w2,w3],[w46,w0,w1,w64,w4,w2,w3],[w0,w1,w64,w4,w2,w3,w55],[w9,w0,w64,w4,w2,w3,w6],[w11,w9,w0,w64,w4,w2,w3],[w9,w0,w1,w251,w4,w2,w3],[w9,w0,w1,w4,w2,w3,w252],[w253,w9,w0,w1,w4,w2,w3],[w254,w9,w0,w1,w4,w2,w3],[w255,w9,w0,w1,w4,w2,w3],[w46,w9,w0,w1,w4,w2,w54],[w9,w0,w1,w4,w2,w3,w54],[w9,w0,w1,w4,w2,w54],[w146,w9,w0,w1,w4,w2,w3],[w46,w9,w92,w0,w1,w4,w2],[w9,w92,w0,w1,w4,w2,w3],[w9,w92,w0,w1,w4,w2],[w46,w0,w1,w4,w25,w3],[w46,w66,w0,w1,w4,w2,w3],[w46,w9,w0,w4,w2,w3,w6],[w11,w46,w9,w0,w4,w2,w3],[w0,w1,w4,w25,w3,w55],[w9,w0,w147,w1,w4,w25,w3],[w148,w9,w0,w1,w4,w25,w3],[w9,w0,w15,w1,w4,w25,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 294 [12763032420137815855,10457179771729963413,14920670887794206750,17676939539655891094,12498605244176158579,15285463069484208045,7065580292309119467,4545738750197436757,4546358488612546039,2003274434890105847,3886988240840780924,13492603829022204912,15489484745272528661,1293067180024020844,6727547771888712815,10116683626043215,1004558730278149756,14077975295230623729,2306639015926821627,17319536933280619426,8669150772833492371,3743078578602489919,1244666248346006591,4565438499592586303,18415073963983751118,13484555698861726549,17430535017537987573,2188176508478975761,3521635765347276383,11482901373018640885,572493477451955986,1935104253463793020,17825219791707239761,6867441812657581353,717979103825569784,1792677947460023167,11886476330209374847,5185667233454881119,1519952852982554847,378042471385719007]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := [[w9,w0,w1,w4,w25,w3,w6],[w11,w9,w0,w1,w4,w25,w3],[w13,w9,w0,w1,w4,w25,w3],[w9,w0,w1,w4,w149,w25,w3],[w150,w9,w0,w1,w4,w25,w3],[w66,w0,w1,w4,w2,w3,w55],[w9,w0,w15,w1,w4,w2,w55],[w11,w9,w0,w1,w4,w2,w55],[w9,w0,w129,w1,w4,w2,w3],[w256,w9,w0,w1,w4,w2,w3],[w9,w0,w1,w257,w4,w2,w3],[w258,w9,w0,w1,w4,w2,w3],[w66,w9,w0,w15,w1,w4,w2],[w11,w66,w9,w0,w1,w4,w2],[w9,w0,w1,w81,w4,w2,w3],[w0,w15,w1,w81,w4,w2,w3],[w0,w1,w81,w4,w2,w3],[w178,w0,w15,w1,w4,w2,w3],[w11,w9,w0,w15,w4,w2,w3],[w13,w9,w0,w15,w1,w4,w2],[w9,w0,w15,w1,w4,w2,w6],[w9,w0,w15,w4,w2,w3,w6],[w39,w0,w1,w4,w2,w3,w6],[w59,w9,w0,w1,w4,w2,w3],[w59,w0,w1,w4,w2,w3,w6],[w59,w0,w1,w4,w2,w3],[w9,w8,w1,w4,w2,w3,w6],[w9,w8,w1,w4,w2,w3],[w11,w9,w0,w1,w4,w2,w6],[w13,w9,w0,w4,w2,w3,w6],[w14,w9,w0,w1,w4,w3,w6],[w14,w9,w0,w1,w4,w3],[w9,w177,w0,w1,w4,w2,w3],[w11,w13,w9,w0,w1,w4,w2],[w11,w13,w9,w0,w4,w2,w3],[w9,w130,w0,w1,w4,w2,w3],[w18,w0,w1,w71,w4,w2,w3],[w5,w0,w15,w71,w4,w2,w3],[w17,w63,w0,w1,w4,w2,w3],[w13,w5,w63,w0,w4,w2,w3],[w30,w0,w1,w4,w2,w3,w60],[w13,w5,w0,w1,w4,w2,w60],[w31,w53,w0,w1,w4,w2,w3],[w5,w0,w75,w4,w2,w3],[w100,w5,w0,w4,w2,w3],[w5,w53,w0,w1,w4,w2,w6],[w12,w0,w1,w4,w2,w3,w72],[w12,w105,w0,w1,w4,w2,w3],[w12,w0,w1,w4,w2,w3,w118],[w12,w0,w1,w82,w4,w2,w3],[w12,w0,w1,w26,w4,w2,w3],[w12,w0,w26,w4,w2,w3],[w12,w27,w0,w1,w4,w2,w3],[w12,w27,w0,w4,w2,w3],[w12,w17,w0,w1,w4,w2,w6],[w13,w12,w17,w0,w1,w4,w2],[w12,w0,w1,w119,w4,w2,w3],[w12,w0,w78,w1,w4,w2,w3],[w18,w12,w0,w1,w4,w2,w6],[w18,w13,w12,w0,w1,w4,w2],[w5,w0,w1,w93,w4,w2,w3],[w5,w65,w0,w1,w4,w2,w3],[w12,w5,w8,w1,w4,w2,w3],[w14,w12,w5,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 268 [6149665157478201439,2879875070242190639,5184021133309901391,17658648563316682975,4895830969897115149,6587668253248309839,6562059389525699903,16085164389952337905,1007622967169252144,8988255828964958063,11492920123073930738,3189382818533674485,13484352739668287276,16099513184441590773,7815981053002317792,17225695314183151468,3455939595383861471,17574952021851643382,3414562836165132045,3442424335719102452,2129655017023598596,2499692070981435147,14264764473594015967,18320414714543156011,1021159272680991715,15764783360429782431,18064087602980232207,5385957897820528519,17024992589465798788,1004566366956971599,16081369235646799956,17494126837922187521,13455350371858882589,17433095516017381626,14528503117044641892,9154022900967206857,11813524700568488648,11460285638750940075,12968117186881666840]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_2 : List (List Nat) := [[w179,w5,w0,w1,w4,w2,w3],[w180,w5,w0,w1,w4,w2,w3],[w63,w0,w1,w71,w4,w2,w3],[w0,w1,w71,w4,w2,w3,w60],[w12,w0,w15,w71,w4,w2,w3],[w13,w12,w0,w71,w4,w2,w3],[w12,w0,w1,w152,w4,w2,w3],[w12,w0,w1,w4,w2,w3,w259],[w260,w12,w0,w1,w4,w2,w3],[w261,w12,w0,w1,w4,w2,w3],[w63,w53,w0,w1,w4,w2,w3],[w12,w262,w0,w1,w4,w2,w3],[w12,w0,w1,w4,w2,w3,w263],[w264,w12,w0,w1,w4,w2,w3],[w12,w265,w0,w1,w4,w2,w3],[w12,w63,w0,w15,w4,w2,w3],[w13,w12,w63,w0,w4,w2,w3],[w53,w0,w1,w4,w2,w3,w60],[w12,w0,w1,w4,w2,w60,w6],[w13,w12,w0,w1,w4,w2,w60],[w12,w0,w266,w1,w4,w2,w3],[w267,w12,w0,w1,w4,w2,w3],[w12,w53,w0,w75,w4,w2,w3],[w12,w0,w1,w75,w4,w2,w3],[w12,w0,w75,w4,w2,w3],[w100,w12,w53,w0,w4,w2,w3],[w100,w12,w0,w1,w4,w2,w3],[w100,w12,w0,w4,w2,w3],[w12,w53,w0,w1,w4,w2,w6],[w13,w12,w53,w0,w1,w4,w2],[w12,w0,w1,w93,w4,w2,w3],[w0,w15,w1,w93,w4,w2,w3],[w0,w1,w93,w4,w2,w3],[w181,w0,w15,w1,w4,w2,w3],[w11,w12,w0,w15,w4,w2,w3],[w13,w12,w0,w15,w1,w4,w2],[w12,w0,w15,w1,w4,w2,w6],[w12,w0,w15,w4,w2,w3,w6],[w44,w0,w1,w4,w2,w3,w6],[w12,w65,w0,w1,w4,w2,w3],[w65,w0,w1,w4,w2,w3,w6],[w65,w0,w1,w4,w2,w3],[w12,w8,w1,w4,w2,w3,w6],[w12,w8,w1,w4,w2,w3],[w11,w12,w0,w1,w4,w2,w6],[w13,w12,w0,w4,w2,w3,w6],[w14,w12,w0,w1,w4,w3,w6],[w14,w12,w0,w1,w4,w3],[w12,w179,w0,w1,w4,w2,w3],[w11,w13,w12,w0,w1,w4,w2],[w11,w13,w12,w0,w4,w2,w3],[w12,w180,w0,w1,w4,w2,w3],[w101,w0,w1,w24,w4,w2,w3],[w101,w38,w0,w1,w4,w2,w3],[w0,w1,w24,w4,w2,w3,w72],[w0,w1,w4,w2,w41,w3,w72],[w10,w5,w0,w1,w2,w3,w72],[w5,w23,w0,w1,w4,w2,w72],[w5,w151,w0,w1,w4,w2,w3],[w5,w0,w1,w7,w2,w3,w72],[w268,w5,w0,w1,w4,w2,w3],[w10,w105,w5,w0,w1,w2,w3],[w40,w105,w5,w0,w1,w4,w2],[w105,w5,w0,w1,w7,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_2 : LevelN true s21_T 6 s21_d_6_2 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 228 [14916449594495738466,135016592419363850,12710299397404103375,14609978315660718794,6607346421306935993,1287936035103588575,103308947185768433,12365925736800853488,13484516284787855839,10951270754610310315,8362608289947705259,11288266414574948332,4674471416355945628,653549166592163589,2157413904680030687,2160340098626621857,11252748109687532705,13915554477829594610,14325140264228454315,13455136904654616054,11460450124840101370,11672871927078056652,13447487633330404767,11671675736185762506,15130440172247579519,17591586995749727391,16070796966877925841,2157825313737922577,3117086867237500178,17490643035547905835,3110739525420133346,16134691190259965852,2159056136630302241,16077202091180511122,11652844892356458753,29495]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_3 : List (List Nat) := [[w88,w0,w1,w4,w2,w3],[w31,w47,w0,w1,w4,w2,w3],[w10,w31,w0,w1,w24,w2,w3],[w31,w0,w1,w95,w4,w2,w3],[w31,w0,w1,w24,w7,w2,w3],[w31,w0,w1,w7,w41,w3],[w31,w0,w1,w4,w2,w79,w3],[w0,w1,w89,w4,w2,w3],[w94,w31,w0,w1,w4,w2,w3],[w10,w38,w31,w0,w1,w2,w3],[w38,w31,w0,w1,w7,w2,w3],[w5,w0,w269,w1,w4,w2,w3],[w270,w5,w0,w1,w4,w2,w3],[w31,w5,w0,w120,w4,w2,w3],[w31,w5,w0,w1,w4,w48,w3],[w31,w5,w0,w1,w7,w29,w3],[w271,w5,w0,w1,w4,w2,w3],[w31,w5,w8,w1,w4,w2,w3],[w14,w31,w5,w0,w1,w4,w3],[w5,w133,w0,w1,w4,w2,w3],[w42,w31,w5,w0,w1,w7,w3],[w272,w5,w0,w1,w4,w2,w3],[w154,w5,w0,w1,w4,w2,w3],[w52,w0,w1,w24,w4,w2,w3],[w0,w1,w90,w4,w2,w3],[w18,w47,w0,w1,w4,w2,w3],[w18,w10,w0,w1,w24,w2,w3],[w18,w0,w24,w4,w2,w6],[w18,w0,w1,w24,w7,w2,w3],[w5,w0,w1,w24,w4,w36,w3],[w5,w47,w0,w1,w4,w155,w3],[w5,w47,w23,w1,w4,w2,w3],[w5,w47,w0,w4,w2,w3,w6],[w11,w5,w47,w0,w4,w2,w3],[w10,w5,w0,w24,w2,w3,w6],[w11,w10,w5,w0,w24,w2,w3],[w10,w5,w0,w1,w95,w2,w3],[w116,w10,w5,w0,w1,w2,w3],[w106,w5,w0,w24,w4,w2,w3],[w273,w5,w0,w1,w4,w2,w3],[w5,w23,w0,w24,w4,w2,w6],[w5,w0,w1,w274,w4,w2,w3],[w5,w0,w1,w24,w4,w48,w3],[w40,w5,w0,w24,w4,w2,w6],[w275,w5,w0,w1,w4,w2,w3],[w5,w0,w24,w7,w2,w3,w6],[w5,w0,w1,w182,w4,w2,w3],[w11,w5,w0,w182,w4,w2,w3],[w11,w5,w0,w24,w7,w2,w3],[w276,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w95,w7,w2,w3],[w5,w277,w0,w1,w4,w2,w3],[w116,w5,w0,w1,w7,w2,w3],[w42,w5,w0,w1,w24,w7,w3],[w5,w0,w1,w278,w4,w2,w3],[w5,w0,w183,w24,w4,w2,w3],[w5,w0,w1,w279,w4,w2,w3],[w16,w83,w0,w1,w4,w2,w3],[w83,w0,w1,w4,w2,w3,w32],[w5,w83,w23,w1,w4,w2,w3],[w10,w5,w0,w1,w2,w3,w118],[w5,w280,w0,w1,w4,w2,w3],[w5,w0,w1,w7,w2,w3,w118],[w16,w0,w1,w82,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_3 : LevelN true s21_T 6 s21_d_6_3 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 180 [1944747859012091551,2161339706921394655,5700133474903781730,18392685613625253371,17874658763382001488,15352578701565856522,3098265220719836380,18010931933804101439,2158967906475717087,12646703685725822835,17579536297345883636,4573460255572318976,2159812331896430367,2159812333503098787,1152096230905602003,1449586986091139325,16104959829478027743,13307973027352801857,12382641362944378869,16117254956875334111,18263255367792572672,4558188523860504350,2158141155435312119,18066543807097073796,11282675927154109911,14761545015383525647,16713239787466611675,13022750998221851437,17819490605305279352,17559486697349038621,5899494472196141482,0]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_4 : List (List Nat) := [[w281,w5,w0,w1,w4,w2,w3],[w10,w5,w0,w1,w82,w2,w3],[w5,w0,w1,w82,w7,w2,w3],[w30,w76,w0,w1,w4,w2,w3],[w30,w0,w1,w4,w2,w3,w22],[w30,w0,w1,w4,w2,w22],[w30,w10,w16,w0,w1,w2,w3],[w30,w16,w0,w1,w7,w2,w3],[w30,w10,w0,w1,w2,w3,w32],[w30,w84,w0,w1,w4,w2,w3],[w30,w0,w1,w7,w2,w3,w32],[w30,w5,w0,w1,w4,w36,w3],[w5,w0,w282,w1,w4,w2,w3],[w283,w5,w0,w1,w4,w2,w3],[w30,w5,w0,w107,w4,w2,w3],[w30,w5,w0,w1,w4,w48,w3],[w42,w30,w5,w0,w1,w7,w3],[w5,w0,w1,w284,w4,w2,w3],[w157,w5,w0,w1,w4,w2,w3],[w76,w17,w0,w1,w4,w2,w3],[w76,w5,w0,w4,w2,w3,w6],[w11,w76,w5,w0,w4,w2,w3],[w58,w0,w1,w4,w2,w3,w22],[w17,w0,w1,w4,w2,w22],[w10,w5,w0,w1,w2,w3,w22],[w5,w23,w0,w1,w4,w2,w22],[w5,w69,w0,w1,w4,w2,w3],[w13,w5,w0,w1,w4,w2,w22],[w5,w0,w1,w7,w2,w3,w22],[w42,w5,w0,w1,w4,w2,w22],[w58,w0,w1,w4,w2,w22],[w45,w5,w0,w1,w4,w2,w22],[w10,w5,w0,w1,w2,w22],[w5,w69,w0,w1,w4,w2,w22],[w5,w0,w1,w4,w2,w29,w22],[w5,w0,w1,w7,w2,w22],[w158,w5,w0,w1,w4,w2,w22],[w132,w5,w0,w1,w4,w2,w3],[w10,w5,w28,w0,w1,w2,w3],[w40,w5,w28,w0,w1,w4,w2],[w5,w28,w0,w1,w4,w2,w6],[w5,w28,w0,w4,w2,w6],[w5,w28,w0,w1,w7,w2,w3],[w5,w28,w0,w1,w4,w2,w62],[w132,w5,w28,w0,w1,w4,w2],[w27,w5,w28,w0,w4,w2],[w5,w28,w0,w1,w4,w2,w285],[w45,w5,w28,w0,w1,w4,w2],[w10,w5,w28,w0,w1,w2],[w5,w28,w0,w1,w4,w2,w29],[w5,w28,w0,w1,w7,w2],[w16,w0,w1,w4,w2,w131,w3],[w58,w16,w0,w4,w2,w3,w6],[w11,w58,w16,w0,w4,w2,w3],[w77,w16,w0,w1,w4,w2,w3],[w16,w0,w26,w4,w2,w3],[w10,w16,w17,w0,w1,w2,w3],[w16,w17,w0,w1,w4,w2,w6],[w16,w17,w0,w4,w2,w3,w6],[w11,w16,w17,w0,w4,w2,w3],[w13,w16,w17,w0,w1,w4,w2],[w16,w17,w0,w1,w7,w2,w3],[w10,w16,w5,w0,w2,w3,w6],[w11,w10,w16,w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_4 : LevelN true s21_T 6 s21_d_6_4 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 293 [2159256933720629681,12929558681438760898,17705265931968847349,2161076682548516125,1008562086620540757,16116962150701707074,8525840766639928864,5899666162518712139,2158835876724284919,18256367062571360149,25852772708209119,17662554238485287391,410397241909235375,2157402051393737231,3407901071370115846,6710627720345558519,1034698792989975007,16658553279388539648,6758879536829159665,14755436352575173135,8056072180838746876,8024606357598877140,5430532966013950724,8282371184343756619,3442141984637026123,414242598963585271,4008695905316622863,16108532496317745392,15664046584462899297,4586386192773216472,7352399808060848818,10337720952736735711,2818674413179182577,17406258126841049279,16108532473227210004,17998574752852407665,15668549958431106845,70048549266456824,17685579168021532687,1030071975098433307,17431418552202293647,16091906890802483003,2159284568108955985,15058543022077619109,10355778830873612767,12640195069208894962,18066696846578624766,8205549689273932752,3867761650568701]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_5 : List (List Nat) := [[w5,w0,w286,w1,w4,w2,w3],[w16,w5,w0,w121,w4,w2,w3],[w16,w5,w23,w0,w4,w2,w6],[w159,w5,w0,w1,w4,w2,w3],[w16,w5,w0,w1,w4,w48,w3],[w40,w16,w5,w0,w4,w2,w6],[w16,w5,w0,w1,w7,w29,w3],[w16,w5,w8,w1,w4,w2,w3],[w14,w16,w5,w0,w1,w4,w3],[w5,w133,w0,w4,w2,w3,w6],[w16,w19,w0,w4,w2,w3,w6],[w16,w5,w8,w4,w2,w3,w6],[w51,w16,w5,w4,w2,w3,w6],[w16,w5,w0,w7,w2,w3,w6],[w16,w5,w0,w57,w2,w3,w6],[w16,w5,w0,w4,w61,w3,w6],[w14,w16,w5,w0,w4,w3,w6],[w11,w16,w5,w0,w7,w2,w3],[w42,w16,w5,w0,w1,w7,w3],[w5,w287,w0,w1,w4,w2,w3],[w160,w5,w0,w1,w4,w2,w3],[w16,w5,w0,w112,w4,w2,w3],[w0,w78,w1,w4,w2,w41,w3],[w18,w113,w0,w1,w4,w2,w3],[w18,w0,w1,w4,w2,w41,w6],[w18,w13,w0,w1,w4,w2,w41],[w18,w0,w1,w7,w41,w3],[w113,w5,w0,w1,w7,w3],[w161,w5,w0,w1,w4,w2,w3],[w5,w0,w15,w1,w7,w41,w3],[w5,w8,w1,w4,w2,w41,w3],[w5,w0,w1,w7,w41,w3,w6],[w5,w0,w1,w4,w2,w79,w6],[w5,w0,w1,w4,w2,w162,w3],[w5,w0,w1,w4,w2,w163,w3],[w11,w5,w0,w1,w7,w41,w3],[w5,w0,w288,w1,w4,w2,w3],[w13,w5,w0,w1,w7,w41,w3],[w184,w13,w5,w0,w1,w4,w2],[w5,w0,w1,w7,w79,w3],[w5,w0,w4,w2,w164,w3],[w289,w5,w0,w4,w2,w3],[w0,w1,w137,w4,w2,w3,w32],[w11,w5,w0,w137,w4,w2,w3],[w5,w0,w185,w4,w2,w3,w6],[w58,w0,w70,w1,w4,w2,w3],[w5,w0,w1,w290,w4,w2,w3],[w5,w0,w1,w4,w2,w291,w3],[w58,w5,w8,w1,w4,w2,w3],[w292,w5,w0,w1,w4,w2,w3],[w293,w5,w0,w1,w4,w2,w3],[w77,w0,w1,w4,w2,w3,w32],[w77,w5,w0,w1,w4,w2,w6],[w13,w77,w5,w0,w1,w4,w2],[w0,w1,w26,w4,w2,w3,w32],[w5,w21,w0,w26,w4,w2,w3],[w5,w68,w0,w1,w4,w2,w3],[w10,w5,w0,w1,w26,w2,w3],[w50,w5,w0,w26,w4,w2,w3],[w11,w5,w0,w26,w4,w2,w3],[w5,w0,w1,w26,w7,w2,w3],[w0,w26,w4,w2,w3,w32],[w5,w68,w0,w26,w4,w2,w3],[w10,w5,w0,w26,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_5 : LevelN true s21_T 6 s21_d_6_5 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 292 [17897832218999920640,2159840217309105464,584896942738110870,16089382825680921055,17635927870672270465,17406181142394167158,13783532130951491597,1120086739237459184,13784242484180749817,8655337943496793589,18171861703270448920,13391972184834617448,11358351721056922616,10878039201494454543,15064277902882305983,18379062755934012662,1111699168575846384,17363222773652844799,8697785145850128399,16077019336346010079,6809969627118370560,13193609541856260909,1809871020859586058,13795854670757048762,8703404986814500346,5416405517834049471,5435083111720509683,7893686377703862303,1111716175820329439,5730906028752990694,3301970089157186294,16097587190436172255,10444497708255921472,1990594675034355983,13167386842899722707,12329536002478438341,16077058442023324447,15819208097678432769,17922833297230901903,10511181132098950941,12378458013567011833,2160233661761191615,18244074522725261248,13632131007538530845,3866703909732045]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_6 : List (List Nat) := [[w40,w5,w0,w26,w4,w2,w3],[w294,w5,w0,w26,w4,w2,w3],[w5,w0,w26,w7,w2,w3],[w5,w0,w26,w4,w2,w3,w62],[w134,w5,w0,w1,w4,w2,w3],[w45,w27,w5,w0,w4,w2,w3],[w10,w27,w5,w0,w1,w2,w3],[w27,w5,w0,w4,w2,w29,w3],[w27,w5,w0,w4,w2,w3,w6],[w27,w5,w0,w4,w2,w6],[w27,w5,w0,w1,w7,w2,w3],[w27,w134,w5,w0,w4,w2,w3],[w27,w5,w0,w4,w2,w165,w3],[w10,w27,w5,w0,w2,w3],[w40,w27,w5,w0,w4,w2,w3],[w27,w5,w0,w7,w2,w3],[w27,w5,w0,w4,w2,w3,w62],[w91,w0,w1,w4,w2,w3],[w10,w17,w0,w1,w2,w3,w32],[w17,w84,w0,w1,w4,w2,w3],[w17,w0,w70,w1,w4,w2,w3],[w17,w0,w1,w7,w2,w3,w32],[w5,w0,w295,w1,w4,w2,w3],[w17,w5,w0,w1,w4,w36,w3],[w17,w5,w0,w1,w4,w2,w108],[w17,w5,w21,w0,w4,w2,w6],[w5,w166,w0,w1,w4,w2,w3],[w45,w17,w5,w0,w4,w2,w6],[w10,w17,w5,w0,w1,w2,w6],[w13,w10,w17,w5,w0,w1,w2],[w17,w5,w0,w1,w4,w48,w3],[w110,w5,w0,w1,w4,w2,w3],[w17,w5,w0,w4,w2,w29,w6],[w17,w5,w0,w1,w7,w29,w3],[w5,w296,w0,w1,w4,w2,w3],[w17,w5,w0,w1,w4,w2,w186],[w50,w17,w5,w0,w4,w2,w6],[w135,w5,w0,w1,w4,w2,w3],[w17,w5,w8,w1,w4,w2,w3],[w14,w17,w5,w0,w1,w4,w3],[w135,w5,w0,w1,w4,w2,w6],[w20,w17,w0,w1,w4,w2,w6],[w17,w5,w8,w1,w4,w2,w6],[w51,w17,w5,w1,w4,w2,w6],[w17,w5,w0,w1,w7,w2,w6],[w17,w5,w0,w1,w57,w2,w6],[w17,w5,w0,w1,w4,w61,w6],[w14,w17,w5,w0,w1,w4,w6],[w5,w297,w0,w1,w4,w2,w3],[w13,w17,w5,w0,w1,w7,w2],[w5,w0,w1,w4,w36,w3,w32],[w298,w5,w0,w1,w4,w2,w3],[w5,w21,w84,w1,w4,w2,w3],[w5,w0,w1,w122,w4,w2,w32],[w5,w0,w1,w299,w4,w2,w3],[w10,w5,w0,w70,w1,w2,w3],[w117,w10,w5,w0,w1,w2,w3],[w5,w0,w1,w7,w29,w3,w32],[w5,w0,w1,w4,w2,w167,w3],[w5,w0,w1,w4,w2,w300,w3],[w187,w5,w0,w1,w4,w2,w3],[w5,w0,w301,w1,w4,w2,w3],[w302,w5,w0,w1,w4,w2,w3],[w5,w0,w70,w1,w7,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_6 : LevelN true s21_T 6 s21_d_6_6 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 211 [15200108200473000625,15500818990774536991,14466106024051837835,12825907442088017608,14770788572594151857,17996813057888155535,16079247186868328989,11093975990859163297,17838628510351089499,11664318613789055517,18022841255005396476,17460324864902607327,13893600873073991675,17460190759524000255,16139882915884547960,18428488816909415089,2247010940383693611,17735171403310682054,17496285669340694813,2158015646404829080,7574486468718739273,2157533800103280319,2157572723851458169,16126489185664229275,16117008613123158433,17925680753058642865,438202987930580872,7395437553280567745,17712510128700383067,9004612224642944936,2160216951987216863,17636024999447531483,18126946847401566028,17856503270870088221,338239561259764765,2157355896069147649,249022590822121852]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_7 : List (List Nat) := [[w5,w303,w0,w1,w4,w2,w3],[w117,w5,w0,w1,w7,w2,w3],[w42,w5,w0,w1,w7,w3,w32],[w38,w52,w0,w1,w4,w2,w3],[w5,w21,w52,w1,w4,w2,w3],[w10,w5,w52,w1,w2,w3],[w5,w52,w0,w1,w4,w2,w6],[w13,w5,w52,w0,w1,w4,w2],[w5,w304,w0,w1,w4,w2,w3],[w10,w5,w0,w1,w119,w2,w3],[w5,w0,w1,w119,w7,w2,w3],[w38,w0,w78,w1,w4,w2,w3],[w305,w5,w0,w1,w4,w2,w3],[w10,w5,w0,w78,w1,w2,w3],[w5,w0,w78,w1,w7,w2,w3],[w18,w94,w0,w1,w4,w2,w3],[w18,w0,w1,w73,w4,w2,w3],[w18,w10,w38,w0,w1,w2,w3],[w18,w38,w0,w1,w7,w2,w3],[w5,w306,w0,w1,w4,w2,w3],[w18,w5,w0,w1,w4,w36,w3],[w18,w98,w5,w0,w1,w4,w2],[w18,w5,w21,w0,w4,w2,w6],[w307,w5,w0,w1,w4,w2,w3],[w18,w45,w5,w0,w4,w2,w6],[w18,w10,w5,w0,w1,w2,w6],[w18,w13,w10,w5,w0,w1,w2],[w5,w0,w1,w4,w2,w168,w3],[w18,w5,w0,w4,w2,w29,w6],[w18,w5,w0,w1,w7,w29,w3],[w308,w5,w0,w1,w4,w2,w3],[w18,w5,w0,w1,w4,w2,w188],[w18,w50,w5,w0,w4,w2,w6],[w18,w5,w0,w1,w7,w2,w6],[w13,w187,w5,w0,w1,w4,w2],[w18,w13,w5,w0,w1,w7,w2],[w18,w42,w5,w0,w1,w7,w3],[w94,w5,w0,w1,w4,w309,w3],[w5,w21,w0,w73,w4,w2,w3],[w5,w144,w0,w1,w4,w2,w3],[w10,w5,w0,w1,w73,w2,w3],[w50,w5,w0,w73,w4,w2,w3],[w5,w0,w1,w73,w7,w2,w3],[w310,w5,w0,w1,w4,w2,w3],[w45,w85,w5,w0,w4,w2,w3],[w10,w85,w5,w0,w1,w2,w3],[w85,w5,w0,w4,w2,w29,w3],[w85,w5,w0,w1,w7,w2,w3],[w5,w0,w311,w1,w4,w2,w3],[w38,w5,w0,w1,w4,w36,w3],[w312,w5,w0,w1,w4,w2,w3],[w38,w5,w0,w1,w4,w2,w138],[w38,w5,w0,w1,w4,w48,w3],[w313,w5,w0,w1,w4,w2,w3],[w38,w5,w0,w1,w7,w29,w3],[w314,w5,w0,w1,w4,w2,w3],[w38,w5,w8,w1,w4,w2,w3],[w14,w38,w5,w0,w1,w4,w3],[w5,w0,w189,w1,w4,w36,w3],[w124,w5,w0,w1,w4,w36,w3],[w5,w21,w1,w122,w4,w2,w3],[w5,w0,w1,w4,w36,w3,w108],[w98,w5,w0,w1,w4,w36,w3],[w5,w21,w23,w1,w4,w36,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_7 : LevelN true s21_T 6 s21_d_6_7 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 138 [2085464919179239856,16113258372836934111,11370258709917514433,18282883708546436059,2160741952415289316,4008688344275832748,13410330853007126327,17424228184726486221,3962536410951420957,2157311740030692600,12820655201929256940,2157660696216401146,360219660824587260,14481729118820547727,17316236078191071711,4557114396126953441,13603716221507542519,17542595731959265476,2159693918402264349,2158580877741214525,18000717471709515613,32029]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_8 : List (List Nat) := [[w5,w21,w0,w4,w36,w3,w6],[w5,w0,w1,w4,w36,w3,w6],[w5,w0,w4,w36,w3,w6],[w11,w5,w0,w4,w36,w3],[w13,w5,w0,w1,w4,w36,w3],[w169,w21,w0,w1,w4,w2,w3],[w170,w21,w0,w1,w4,w2,w3],[w5,w21,w23,w1,w4,w2,w108],[w5,w21,w8,w1,w4,w2,w3],[w98,w5,w21,w23,w1,w4,w2],[w11,w98,w5,w0,w4,w2],[w5,w23,w8,w1,w4,w2,w3],[w5,w21,w23,w121,w4,w2,w3],[w106,w5,w21,w23,w4,w2,w3],[w5,w21,w23,w1,w4,w2,w6],[w5,w21,w23,w4,w2,w3,w6],[w5,w21,w23,w4,w2,w6],[w11,w5,w21,w23,w4,w2,w3],[w13,w5,w21,w23,w1,w4,w2],[w19,w21,w0,w1,w4,w2,w3],[w20,w21,w0,w1,w4,w2,w3],[w14,w5,w21,w0,w1,w4,w3],[w19,w21,w0,w4,w2,w3,w6],[w20,w21,w0,w4,w2,w3,w6],[w99,w5,w0,w4,w2,w3,w6],[w5,w21,w8,w4,w2,w3,w6],[w14,w5,w21,w0,w4,w3,w6],[w45,w0,w1,w315,w4,w2,w3],[w316,w45,w0,w1,w4,w2,w3],[w45,w0,w1,w35,w4,w2,w3],[w33,w45,w0,w1,w4,w2,w3],[w11,w317,w5,w0,w4,w2,w3],[w10,w0,w15,w1,w35,w2,w3],[w10,w0,w1,w35,w2,w3],[w33,w10,w0,w15,w1,w2,w3],[w33,w10,w0,w1,w2,w3],[w11,w10,w5,w0,w15,w2,w3],[w13,w10,w5,w0,w15,w1,w2],[w10,w5,w0,w15,w1,w2,w6],[w10,w5,w0,w15,w2,w3,w6],[w5,w0,w86,w1,w2,w3,w6],[w5,w0,w86,w1,w2,w3],[w10,w19,w0,w1,w2,w3,w6],[w10,w19,w0,w1,w2,w3],[w10,w20,w0,w1,w2,w3,w6],[w10,w20,w0,w1,w2,w3],[w10,w5,w8,w1,w2,w3,w6],[w10,w5,w8,w1,w2,w3],[w11,w10,w5,w0,w1,w2,w6],[w13,w10,w5,w0,w2,w3,w6],[w14,w10,w5,w0,w1,w3,w6],[w14,w10,w5,w0,w1,w3],[w11,w13,w10,w5,w0,w1,w2],[w11,w13,w10,w5,w0,w2,w3],[w5,w23,w107,w1,w4,w2,w3],[w318,w23,w0,w1,w4,w2,w3],[w319,w23,w0,w1,w4,w2,w3],[w13,w106,w5,w0,w4,w2],[w19,w23,w0,w1,w4,w2,w3],[w20,w23,w0,w1,w4,w2,w3],[w14,w5,w23,w0,w1,w4,w3],[w19,w23,w0,w1,w4,w2,w6],[w20,w23,w0,w1,w4,w2,w6],[w80,w5,w0,w1,w4,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_8 : LevelN true s21_T 6 s21_d_6_8 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 269 [15122902632640986671,6138219760864534008,2161378035728822967,3145467345880866733,15182429145535294763,17490027321806775906,14942840161503751397,17343873120877747702,1005118827363249052,18117765156917943686,17776472791202864556,12745713865117793565,801110711921062576,17087212041496485150,9509239914602028908,14658986018411241371,2158023338020904434,12030871753133776686,12817771399388324319,9515538433525670642,18279127905967537580,14685336561138782108,13616037399753405691,16919387984999079884,1976550236945892081,17861803261169875919,18289061968203451933,16275898692943199773,18366206900471640252,3214333402590944145,17446712951393013199,2246414259085643549,13699377005042257330,17428739203204767707,14722820025213568706,18311065571695578220,16191551026130711007,18230236125422624240,17428875711085746971,1005063518269939184,3110613619421649671,6858109163562131935,15591707300295247567,14659106303198024397,9159748568066498034,11465593519921488351]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_9 : List (List Nat) := [[w5,w23,w8,w1,w4,w2,w6],[w14,w5,w23,w0,w1,w4,w6],[w5,w190,w0,w1,w4,w48,w3],[w191,w5,w0,w1,w4,w48,w3],[w5,w0,w1,w120,w4,w48,w3],[w5,w0,w107,w1,w4,w48,w3],[w40,w0,w1,w171,w4,w2,w3],[w40,w172,w0,w1,w4,w2,w3],[w40,w13,w5,w0,w1,w4,w48],[w5,w0,w15,w1,w4,w48,w3],[w13,w5,w0,w1,w4,w48,w3],[w40,w0,w1,w35,w4,w2,w3],[w40,w33,w0,w1,w4,w2,w3],[w13,w320,w5,w0,w1,w4,w2],[w0,w1,w35,w4,w2,w29,w3],[w33,w0,w1,w4,w2,w29,w3],[w5,w0,w15,w1,w7,w29,w3],[w5,w0,w7,w29,w3,w6],[w11,w5,w0,w1,w7,w29,w3],[w11,w5,w0,w4,w2,w173,w3],[w11,w5,w0,w7,w29,w3],[w5,w0,w1,w7,w192,w3],[w50,w19,w0,w1,w4,w2,w3],[w50,w20,w0,w1,w4,w2,w3],[w50,w5,w8,w1,w4,w2,w3],[w5,w0,w4,w2,w321,w3,w6],[w50,w19,w0,w4,w2,w3,w6],[w50,w20,w0,w4,w2,w3,w6],[w50,w5,w8,w4,w2,w3,w6],[w33,w0,w1,w35,w4,w2,w3],[w67,w0,w1,w35,w4,w2,w3],[w96,w0,w15,w1,w4,w2,w3],[w11,w0,w35,w4,w2,w3],[w0,w1,w35,w4,w2,w97,w3],[w0,w15,w1,w35,w7,w2,w3],[w96,w0,w1,w4,w2,w3],[w0,w1,w35,w4,w2,w3,w6],[w0,w35,w4,w2,w3,w6],[w0,w1,w35,w7,w2,w3],[w0,w1,w35,w4,w2,w3,w62],[w102,w0,w15,w1,w4,w2,w3],[w33,w67,w0,w1,w4,w2,w3],[w33,w0,w1,w4,w2,w97,w3],[w33,w13,w0,w1,w4,w2],[w33,w0,w15,w1,w7,w2,w3],[w102,w0,w1,w4,w2,w3],[w33,w0,w1,w4,w2,w3,w6],[w33,w0,w1,w4,w2,w6],[w33,w0,w1,w7,w2,w3],[w33,w0,w1,w4,w2,w3,w62],[w11,w67,w5,w0,w4,w2,w3],[w67,w13,w5,w0,w1,w4,w2],[w178,w67,w0,w1,w4,w2,w3],[w181,w67,w0,w1,w4,w2,w3],[w67,w5,w0,w1,w4,w2,w6],[w67,w5,w0,w4,w2,w3,w6],[w11,w5,w0,w15,w7,w2,w3],[w5,w0,w15,w1,w7,w97,w3],[w13,w5,w0,w15,w1,w7,w2],[w19,w0,w15,w1,w4,w2,w3],[w20,w0,w15,w1,w4,w2,w3],[w5,w8,w15,w1,w4,w2,w3],[w49,w5,w0,w1,w4,w2,w3],[w14,w5,w0,w15,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_9 : LevelN true s21_T 6 s21_d_6_9 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 316 [2160023436929855967,17428841626300525342,16118134558648491867,2160259152236051248,18226594568378310591,5750848216390164253,3449508802525647091,2159229442673473484,17428911994943024383,17297748730554929375,3142153047678448847,3282168848625404958,13894400045164080493,206884305346545624,16109654927398717392,10444091411645974288,12902585303703555341,1116102110255298260,15481338592941519091,14903200442135075014,17613824029302501846,14348188225828626209,1165864688061263355,16112788948637582047,5777542190167028482,12971175557428806367,11749310899886763512,13599941847312162748,3521740280023220959,18140698270866877947,13259406131990843249,17082019116806581754,15059195889022007985,17428682877020431902,5422384511757268222,8213376971474713675,2234594519066263724,84999705425096176,16098380948257120172,3310729426905198866,1360019948853742385,1359821746601849106,8005501142051073524,3423292931569692147,15398953776406670844,18266070085672107375,18271435706710591229,16077477435103021854,2390839737150799857,18070366790064021420,4674701426146712705,13592723429120744136,10444976593042060891,1961615610437042911,3310206137868096223,16113929975900594064,1554]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_10 : List (List Nat) := [[w49,w5,w0,w1,w4,w2],[w5,w0,w15,w1,w7,w2,w6],[w49,w5,w0,w4,w2,w3],[w5,w0,w15,w7,w2,w3,w6],[w20,w19,w0,w1,w4,w2,w3],[w19,w5,w8,w1,w4,w2,w3],[w51,w19,w5,w1,w4,w2,w3],[w19,w5,w0,w1,w57,w2,w3],[w19,w5,w0,w1,w4,w61,w3],[w14,w19,w5,w0,w1,w4,w3],[w114,w0,w1,w4,w2,w3,w6],[w19,w8,w0,w1,w4,w2,w3],[w19,w8,w1,w4,w2,w3],[w51,w19,w1,w4,w2,w3],[w19,w0,w1,w7,w2,w3,w6],[w19,w0,w1,w57,w2,w3],[w19,w0,w1,w4,w61,w3],[w14,w19,w0,w1,w4,w2,w3],[w14,w19,w0,w1,w4,w3],[w114,w0,w1,w4,w2,w3],[w19,w0,w1,w7,w2,w3],[w42,w19,w0,w1,w4,w2,w3],[w20,w5,w8,w1,w4,w2,w3],[w51,w20,w5,w1,w4,w2,w3],[w20,w5,w0,w1,w57,w2,w3],[w20,w5,w0,w1,w4,w61,w3],[w14,w20,w5,w0,w1,w4,w3],[w104,w0,w1,w4,w2,w3,w6],[w20,w8,w0,w1,w4,w2,w3],[w20,w8,w1,w4,w2,w3],[w51,w20,w1,w4,w2,w3],[w20,w0,w1,w7,w2,w3,w6],[w20,w0,w1,w57,w2,w3],[w20,w0,w1,w4,w61,w3],[w14,w20,w0,w1,w4,w2,w3],[w14,w20,w0,w1,w4,w3],[w104,w0,w1,w4,w2,w3],[w20,w0,w1,w7,w2,w3],[w42,w20,w0,w1,w4,w2,w3],[w14,w5,w8,w0,w1,w4,w3],[w39,w8,w0,w1,w4,w2,w3],[w44,w8,w0,w1,w4,w2,w3],[w39,w8,w1,w4,w2,w3,w6],[w44,w8,w1,w4,w2,w3,w6],[w87,w5,w8,w1,w2,w3,w6],[w5,w8,w1,w7,w2,w3,w6],[w5,w8,w1,w57,w2,w3],[w5,w8,w1,w4,w61,w3],[w14,w5,w8,w1,w4,w2,w3],[w14,w5,w8,w1,w4,w3],[w39,w5,w8,w1,w4,w2,w3],[w39,w8,w1,w4,w2,w3],[w5,w8,w322,w1,w4,w2,w3],[w323,w5,w8,w1,w4,w2,w3],[w44,w5,w8,w1,w4,w2,w3],[w44,w8,w1,w4,w2,w3],[w87,w5,w8,w1,w2,w3],[w5,w8,w1,w4,w2,w324,w3],[w176,w5,w8,w1,w4,w2,w3],[w5,w8,w1,w7,w2,w3],[w42,w5,w8,w1,w4,w2,w3],[w14,w51,w5,w1,w4,w3],[w5,w123,w0,w1,w4,w2,w6],[w11,w5,w0,w1,w7,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_10 : LevelN true s21_T 6 s21_d_6_10 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 396 [2158807179723412191,1359961871923470273,15072976287828094461,17375695512803414751,3313751171544543079,16081721148011896626,9724473083607716642,17492078761275050228,16114440626424795693,14831799290110678562,2252644109220195826,17952156814861975373,3189325663850963501,14166669973812070670,14466347204191429106,3229694400716221938,11669423730203358252,2252397544238696991,2512958211884962018,16120054542538780158,17428670171061372450,14463907367716516112,15985747621000112306,3310934978751046141,11209346948565629219,14065550241580422863,1171830863436314310,3665768387724573983,6699459575606615541,17884602756027003615,7823006284049584941,3312597840727156985,5907089796430064771,16630543926738760415,3417380420699771376,16099503413702971894,3313860837448219442,16104020434499641315,17784537907904511794,5432168974520353837,17117210346019244908,16099503438868848621,2440887207565062466,4548057567747343348,3759928232100638192,16099513192822021839,6065771211797623874,17889106359949345503,16115055915230522569,3312713136304159554,18249394016492904338,16072093799481844269,17672934127591145026,3310902949137323053,16335730002257698676,17317149757028741584,16106048686179423533,4561375524033526850,5971539207040053721,16097323008281357813,3312770120873277266,5971708432197279653,3445815921323879933,16092819389330534868,1598197750229562706,17609882916764148447,825898117913073197,3313896019267886350,2092931576028651350,16133351793548528413,13502600012481033826,3137895185030967984,17343885957189544715,1020981083127137837,10095773255653520057,877279]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_11 : List (List Nat) := [[w5,w109,w0,w4,w2,w3,w6],[w13,w5,w0,w7,w2,w3,w6],[w56,w5,w0,w1,w2,w3,w6],[w56,w5,w0,w1,w2,w3],[w42,w5,w0,w1,w7,w3,w6],[w14,w5,w0,w1,w7,w3,w6],[w14,w5,w0,w1,w57,w3],[w14,w5,w0,w1,w115,w3,w6],[w13,w5,w123,w0,w1,w4,w2],[w11,w5,w0,w1,w7,w193,w3],[w11,w13,w5,w0,w1,w7,w2],[w11,w5,w109,w0,w4,w2,w3],[w11,w13,w5,w0,w7,w2,w3],[w11,w42,w5,w0,w1,w7,w3],[w13,w5,w0,w1,w4,w194,w3],[w5,w109,w0,w1,w4,w194,w3],[w5,w0,w1,w112,w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_11 : LevelN true s21_T 6 s21_d_6_11 := levelStep_fast (nl := 430) (nx := s21_x_5) (decHints s21_P 98 [3313561769723746349,430578377355878307,1947228193768170207,16094772126698900235,17378821109048193489,949668181582897887,6657128476970201823,16128003738037530099,17320733304972770098,3311040295028366085,11181071379345891075,7570499493877211231,17499034987950973663,13802454422540740365,12890063789154941125,4159558895049226105,3]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6 : List (List Nat) := (((s21_d_6_0 ++ (s21_d_6_1 ++ s21_d_6_2)) ++ (s21_d_6_3 ++ (s21_d_6_4 ++ s21_d_6_5))) ++ ((s21_d_6_6 ++ (s21_d_6_7 ++ s21_d_6_8)) ++ (s21_d_6_9 ++ (s21_d_6_10 ++ s21_d_6_11))))
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append (LevelN_append (LevelN_append s21_l_6_0 (LevelN_append s21_l_6_1 s21_l_6_2)) (LevelN_append s21_l_6_3 (LevelN_append s21_l_6_4 s21_l_6_5))) (LevelN_append (LevelN_append s21_l_6_6 (LevelN_append s21_l_6_7 s21_l_6_8)) (LevelN_append s21_l_6_9 (LevelN_append s21_l_6_10 s21_l_6_11))))
def s21_x_6 := toC16 s21_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_6 : 721 = s21_d_6.length := by decide +kernel
def s21_d_7_0 : List (List Nat) := [[w5,w0,w1,w64,w4,w2,w3],[w46,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w4,w25,w3],[w5,w0,w1,w4,w2,w3,w55],[w66,w5,w0,w1,w4,w2,w3],[w12,w9,w1,w4,w2,w3],[w9,w0,w1,w24,w4,w2,w3],[w16,w9,w0,w1,w4,w2,w3],[w9,w0,w1,w4,w2,w3,w32],[w38,w9,w0,w1,w4,w2,w3],[w9,w5,w0,w15,w1,w4,w2,w3],[w9,w5,w0,w1,w4,w2,w3,w6],[w11,w9,w5,w0,w1,w4,w2,w3],[w13,w9,w5,w0,w1,w4,w2,w3],[w9,w0,w1,w64,w4,w2,w3],[w46,w9,w0,w1,w4,w2,w3],[w9,w0,w1,w4,w25,w3],[w9,w0,w1,w4,w2,w3,w55],[w66,w9,w0,w1,w4,w2,w3],[w9,w0,w15,w1,w4,w2,w3],[w9,w0,w1,w4,w2,w3,w6],[w11,w9,w0,w1,w4,w2,w3],[w13,w9,w0,w1,w4,w2,w3],[w5,w0,w1,w71,w4,w2,w3],[w5,w63,w0,w1,w4,w2,w3],[w5,w0,w1,w4,w2,w3,w60],[w5,w53,w0,w1,w4,w2,w3],[w12,w31,w0,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_0 : LevelN true s21_T 7 s21_d_7_0 := levelStep_fast (nl := 721) (nx := s21_x_6) (decHints s21_P 1022 [3404756645004058545,4692680108002310943,10701528231009036607,2450557432775180212,10836636219830149392,1252295487655404623,6935277397575930285,9102160973399436556,2193340863781953297,17502575792525606543,15065653189249459538,1025853282803326491,15259431842591408649,585774952359795627,12806658742227575312,2035369475556471713,15050895575284977944,13484373228824688064,13484373296424047138,5900311538779378210,16322449397125697310,1159131554419452850,2287742861599391518,17317109929634378736,4755713545962059073,5961564282176020496,11457252008134725805,1251909566128514800,14294415256184438545,2737011966931372752,1869559055471706385,6607549400216985344,11458778269877386576,1017623007060852482,6636368602776731909,8912894217573768974,72467680534716047,6601106008277189620,17527767809400968217,12837615195741969398,17365899282171985755,1006850517067093651,16203694582720708365,1127015588233744712,16283635024514743438,12800621990972052465,17969100812179218671,6061636144720491079,6341034049716216031,1228394187464122363,17626907362477194162,6867723298132668173,13932439536160148986,1231311929911623440,15044133499678278703,6138218722074120538,17316310953819574590,18442486644398354189,5981307873099972637,9215481525310926638,18145532472232895480,3331773059000623465,10384729002715247106,3158089873112822687,15416133604284805819,9200886975200764417,16281968112985710069,3320330595758857759,2159932449043324255,2157641438897069280,10948550989393813488,8435120362965489,12860916839085634319,17666420337459787703,16116683983459389232,4553411564715570705,14263095575641977010,17382189940424268587,837983961251545373,2356157889578655566,17731199128948617739,12838367424725282743,13054628764316777248,1981368099762285394,17560137142971212255,6759275407376284422,8643673479766391679,135069308139307231,8060559455498018296,15869332816360617968,7719850451339976177,17586366036156920431,1006194218270913856,8970115970267835208,2161058385815871083,2602522053182450482,13984262113513709600,11845062951247545540,17637385333051628315,440805972808573168,13402732424259916016,17201083806521729457,5836304622740197616,3317355263083610315,10525502830446387241,13410499080810163023,9232414422418562449,1306334163018645954,15140528572342334598,2025494170573058490,9232099899088761288,788135496772751376,1104151271030305313,12696174149339387157,5304558]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_1 : List (List Nat) := [[w30,w12,w0,w1,w4,w2,w3],[w12,w17,w0,w1,w4,w2,w3],[w18,w12,w0,w1,w4,w2,w3],[w12,w5,w0,w15,w1,w4,w2,w3],[w12,w5,w0,w1,w4,w2,w3,w6],[w11,w12,w5,w0,w1,w4,w2,w3],[w13,w12,w5,w0,w1,w4,w2,w3],[w12,w0,w1,w71,w4,w2,w3],[w12,w63,w0,w1,w4,w2,w3],[w12,w0,w1,w4,w2,w3,w60],[w12,w53,w0,w1,w4,w2,w3],[w12,w0,w15,w1,w4,w2,w3],[w12,w0,w1,w4,w2,w3,w6],[w11,w12,w0,w1,w4,w2,w3],[w13,w12,w0,w1,w4,w2,w3],[w101,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w4,w2,w3,w72],[w105,w5,w0,w1,w4,w2,w3],[w31,w0,w1,w24,w4,w2,w3],[w31,w0,w1,w4,w2,w41,w3],[w38,w31,w0,w1,w4,w2,w3],[w45,w31,w5,w0,w1,w4,w2,w3],[w10,w31,w5,w0,w1,w2,w3],[w31,w5,w23,w0,w1,w4,w2,w3],[w40,w31,w5,w0,w1,w4,w2,w3],[w31,w5,w0,w1,w4,w2,w29,w3],[w31,w5,w0,w1,w4,w2,w3,w6],[w13,w31,w5,w0,w1,w4,w2,w3],[w31,w5,w0,w1,w7,w2,w3],[w31,w5,w0,w1,w4,w2,w3,w62],[w42,w31,w5,w0,w1,w4,w2,w3],[w18,w0,w1,w24,w4,w2,w3],[w5,w21,w0,w1,w24,w4,w2,w3],[w5,w47,w0,w1,w4,w2,w3],[w10,w5,w0,w1,w24,w2,w3],[w5,w23,w0,w1,w24,w4,w2,w3],[w40,w5,w0,w1,w24,w4,w2,w3],[w50,w5,w0,w1,w24,w4,w2,w3],[w5,w0,w15,w1,w24,w4,w2,w3],[w5,w0,w24,w4,w2,w3,w6],[w11,w5,w0,w1,w24,w4,w2,w3],[w11,w5,w0,w24,w4,w2,w3],[w5,w0,w1,w95,w4,w2,w3],[w116,w5,w0,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_1 : LevelN true s21_T 7 s21_d_7_1 := levelStep_fast (nl := 721) (nx := s21_x_6) (decHints s21_P 1131 [5961564277948162305,193392214893993743,17358210597592761857,2380434951516459248,17371564497511190978,2257072775740120906,16101246016954565904,2067751467127785521,13527452299422151135,4115540747590994,13582675042717139101,7070077526573255132,5381819247011541238,3593595432951921679,6554762619388634110,553762099901169921,4439529985583170015,4774342313122807611,17777071269129289744,13891344468734703796,10011516810983047172,1080947800425948352,13525127671505219839,17816767200236729643,5522571999452300317,16201683076823060239,16943134717849391346,6129206631805465088,16949009880740395439,2157314241088261918,2445086311836437,3371994289108344989,16092801818891579922,3016486313192519745,708645525613425339,50698412907802368,16112456432951016176,2159847516753753937,5899633177236987812,360833462489037612,140121211734712768,2161536364510138126,12610749517019602694,2886227170644205049,13001746418119113595,17667888585312549667,14192090410191383492,2137990512453554043,2157319814245035787,2159865108956573828,14275842791611173798,10374871540906533042,3101703570386282224,3124286323666133170,4253401296401027765,2571743341202835055,14207655824717181874,11257824724349050317,18288487945046384540,14100980608024342342,2787908617904447245,17666420336661821106,7747589647140917056,17776975324758539903,17829685993020555226,12831108241626703645,9803766850890306094,9914735549584444955,1247762453249307105,17388663069330534879,2167004450922820125,2159899193983897881,7361462833996087191,11653794171446050880,17449214353020777243,8332136198105519901,9286159661746164023,9358310945579277818,72153380157918704,1004451109116048575,2161515642238570424,364540335165337672,1138655277549097776,6412242772565228757,1155034624238341581,1225247311949399487,10360546273920446943,17433452628072699638,5538245836907920107,4385612189334708971,16998588294108405723,13608995980854680555,109141378838128893,17366334819237019423,11301994284983969821,17437579037490869135,13763382273399285419,17551055298460827322,16955080063546640669,12947495685020445474,17920543695292954488,13311883535954151453,14829606990992293560,16991408441123237771,7574482216164319007,1258635009969875713,1770441438810337776,918453506639140369,18235071600674111711,36115726570866973,9436378356491742192,2319268059049746427,918453428590541568,12745665580365910304,3755852004042160815,1805380224473930115,18089303837362879483,12979368809414631903,18087300252414222831,14754017563135433723,10365962735073352700,11664094538383984887,2158368591557033157,18426530145640646778,17296357605332093469,17307328968733469213,11245764809470233117,13093278768472891871,17587713857639478714,2159351952837974557,4937120862871609242,4796579799767454017,7234744857906158622,14141096791958745441,17997125043581732457,14954361965169817869,324785879224225264,2500024631193241662,9662497576828834015,249732192444647489,17449511236182940912,8332136199663012637,17694888127105007671,25066609437862429]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_2 : List (List Nat) := [[w5,w0,w1,w24,w7,w2,w3],[w5,w0,w1,w24,w4,w2,w3,w62],[w42,w5,w0,w1,w24,w4,w2,w3],[w5,w83,w0,w1,w4,w2,w3],[w5,w0,w1,w4,w2,w3,w118],[w5,w0,w1,w82,w4,w2,w3],[w30,w16,w0,w1,w4,w2,w3],[w30,w0,w1,w4,w2,w3,w32],[w30,w5,w21,w0,w1,w4,w2,w3],[w30,w10,w5,w0,w1,w2,w3],[w30,w5,w23,w0,w1,w4,w2,w3],[w40,w30,w5,w0,w1,w4,w2,w3],[w50,w30,w5,w0,w1,w4,w2,w3],[w30,w5,w0,w15,w1,w4,w2,w3],[w11,w30,w5,w0,w1,w4,w2,w3],[w30,w5,w0,w1,w7,w2,w3],[w30,w5,w0,w1,w4,w2,w3,w62],[w42,w30,w5,w0,w1,w4,w2,w3],[w76,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w4,w2,w3,w22],[w5,w0,w1,w4,w2,w22],[w5,w28,w0,w1,w4,w2,w3],[w5,w28,w0,w1,w4,w2],[w58,w16,w0,w1,w4,w2,w3],[w16,w17,w0,w1,w4,w2,w3],[w45,w16,w5,w0,w1,w4,w2,w3],[w10,w16,w5,w0,w1,w2,w3],[w16,w5,w23,w0,w1,w4,w2,w3],[w40,w16,w5,w0,w1,w4,w2,w3],[w16,w5,w0,w1,w4,w2,w29,w3],[w16,w5,w0,w1,w4,w2,w3,w6],[w16,w5,w0,w4,w2,w3,w6],[w11,w16,w5,w0,w4,w2,w3],[w13,w16,w5,w0,w1,w4,w2,w3],[w16,w5,w0,w1,w7,w2,w3],[w16,w5,w0,w1,w4,w2,w3,w62],[w42,w16,w5,w0,w1,w4,w2,w3],[w18,w0,w1,w4,w2,w41,w3],[w5,w0,w125,w1,w4,w2,w3],[w113,w5,w0,w1,w4,w2,w3],[w5,w0,w15,w1,w4,w2,w41,w3],[w5,w0,w1,w4,w2,w41,w3,w6],[w11,w5,w0,w1,w4,w2,w41,w3],[w13,w5,w0,w1,w4,w2,w41,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_2 : LevelN true s21_T 7 s21_d_7_2 := levelStep_fast (nl := 721) (nx := s21_x_6) (decHints s21_P 1056 [12737508769333509115,18099895156231828660,16069679961321107378,8409258167225876129,12884599646641467255,12817131221876408244,8344960137961342727,10336882109698924288,17387305325306126617,2306424769813130013,8334557683875646970,14181637642064074807,207468077169833156,1007076913448017665,10305931687101845385,8319023318115618298,1231736391917564177,1004896581805217808,4638822691484651417,9002998532887223204,12330276663263334623,2157427567074795264,486915821464981580,10096498351688715760,1004315575483863263,18199291680167301474,1008611728923156452,10156964263361184201,2652265838409459727,12934610874185659586,17502332647917690365,17852795652775103616,5544636873641679844,1269665308835655440,18198848813467295552,1126426901795057536,5542677268571758065,12944687605052296226,10063566815982745464,10096490821890394063,10105598777860034443,2098105747198232591,16102953946860877681,16084408788169356241,2454463995975877073,4224588526270865313,13969935150026949495,868180999062662404,1121305101923111391,16109513434644356592,2157803861861861585,13627318362447142813,13183184112991167122,13410490503303066127,2031050567545585,16099813147642037599,6728906214965514193,2170157648196985311,10583986190123652911,16275835396549469657,14925204521522507619,11057166183956357371,2895252293849309663,1990899192782790130,16275728609190558235,17927975284420611463,1116910016808912604,582368298885710064,16275878043360063278,10295755864622813037,5733049200708386831,17501005061010984289,10227971591049781021,17739430399650955510,1288046257187589908,5700977685909777680,2159425302108900048,18433212345714802941,2157392575387340656,16073356767577247821,2368631235400701937,16113630975239323668,2160867864517409521,138478052072087519,11597295767180591407,935566133109508620,3967513989673061410,14708226391843785932,868103041748950988,1112661520016985307,3314633794280955383,10003021988486836224,3310358135369293569,13920362605142994992,17933861031055994352,3395137845555191853,14769857278278557456,3310175352252568031,3312132624977628288,9994285620465976464,18015207388675091371,13771433435445570550,16116995139858180955,3310993312128561568,207113003802484576,1877437007481409022,1231283772103594719,18000722537622890006,18228822820601849488,206930347396231647,1809869398024990192,13023831639827917569,868260936438390991,5425486736379038522,18150033487766027119,16108051552795377437,1102098730061973697,17429146882304602359,1360052100512313389,17956183728435949762,865044268995104285,3310163821131137327,1359958234354611809,338036171840787,16069016166694195101,1223311000207226898,4768649326752015,2738241556242696193,1953330840369833231,3674970798447359802,1953330849934098499,16159180412177053498,9293038189067447793,6991693367016427383,1115732920339980032,6850783181007616699,2250690453734030004,4621306715410659123,7622838398838923280,16068914955150435039,15471591913755112738,119725956]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_3 : List (List Nat) := [[w5,w0,w1,w7,w41,w3],[w5,w0,w1,w4,w2,w79,w3],[w184,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w137,w4,w2,w3],[w5,w0,w185,w1,w4,w2,w3],[w5,w0,w1,w4,w2,w3,w325],[w5,w0,w1,w4,w2,w131,w3],[w58,w0,w1,w4,w2,w3,w32],[w58,w5,w0,w15,w1,w4,w2,w3],[w58,w5,w0,w1,w4,w2,w3,w6],[w11,w58,w5,w0,w1,w4,w2,w3],[w58,w13,w5,w0,w1,w4,w2,w3],[w77,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w26,w4,w2,w3],[w5,w0,w26,w4,w2,w3],[w27,w5,w0,w1,w4,w2,w3],[w27,w5,w0,w4,w2,w3],[w17,w0,w1,w4,w2,w3,w32],[w17,w5,w21,w0,w1,w4,w2,w3],[w45,w17,w5,w0,w1,w4,w2,w3],[w10,w17,w5,w0,w1,w2,w3],[w40,w17,w5,w0,w1,w4,w2,w3],[w17,w5,w0,w1,w4,w2,w29,w3],[w50,w17,w5,w0,w1,w4,w2,w3],[w17,w5,w0,w1,w4,w2,w3,w6],[w17,w5,w0,w1,w4,w2,w6],[w11,w17,w5,w0,w1,w4,w2,w3],[w13,w17,w5,w0,w1,w4,w2],[w17,w5,w0,w1,w7,w2,w3],[w17,w5,w0,w1,w4,w2,w3,w62],[w5,w21,w0,w1,w4,w2,w3,w32],[w45,w5,w0,w1,w4,w2,w3,w32],[w10,w5,w0,w1,w2,w3,w32],[w5,w23,w0,w1,w4,w2,w3,w32],[w5,w84,w0,w1,w4,w2,w3],[w5,w0,w1,w4,w2,w29,w3,w32],[w50,w5,w0,w1,w4,w2,w3,w32],[w5,w0,w15,w1,w4,w2,w3,w32],[w13,w5,w0,w1,w4,w2,w3,w32],[w5,w0,w70,w1,w4,w2,w3],[w117,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w7,w2,w3,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_3 : LevelN true s21_T 7 s21_d_7_3 := levelStep_fast (nl := 721) (nx := s21_x_6) (decHints s21_P 1096 [5425583331829396453,12767133973675029731,16392631173579400523,16132225900889452145,8301861305387446306,8759225608008163,9224357406237491679,140321939365233136,11686269738536633442,9380425594733473268,33622460450585207,1992355106446181168,11313053052970678811,4751612578887602447,12839186406476824849,2193304978813239793,3459786723465244148,6994143250486872392,1953338993201195730,15145033218453078074,1134065992884623222,11653758129483099098,17429477526354491163,17372653366160871197,8386937128647139297,15068604755523279783,14994752556107967995,11597017727419392251,17761953798425885199,13551280898591194032,97932333308408944,3312242709327065823,4268686918843201059,483244651275321295,4927238305518524353,4224870001097629606,2157536611932439415,16107154974214119295,12614616763048260914,72358375395180051,17024876724714941940,11758330313303470815,3311503574423628817,1953336021591819443,2293227145755064122,17428699747218042395,3665667443103071768,16135531813957190735,17045779686221869122,15200970307780297439,14178226580104687092,2283886634408881662,3405897763769753483,1248673514732388749,460598853178077626,7218707004118052624,18187258673546355190,4818682435250433526,2284501455880859129,2264258240080911894,17736572623656516710,17158143290623628333,18433173769718461153,18168926359898618977,10323059571723419871,17735171355182292988,17389206890673731681,17812544754049554468,72081924475183917,17533321945900274399,7290747620416308525,17732733175795720415,5971522567299040045,1896824173970284792,17589972663106491103,16269848130279662637,15788531900728697075,15842260709723529179,1108153669682414303,17428889996728523574,5971733365453094329,17420537991522495997,4818592313944044845,1180751754925629263,2518007396582174192,3310640708602703351,17606310330842871878,1855234515557913645,1090699901550341616,7292136331176979958,7124513896227298139,17428664868883264953,11902433986736031162,18253898023719162591,16075086481959401005,17915565428667090274,16138136860602918445,3665748681944854642,9225729392149389164,7531816475917321656,16131645340317245308,1004991972805310880,10055161525872331674,16108121548446839519,12943839877453970242,13962786891763775352,17921528860854057137,7124446243472500013,2028640723462480114,4818690389450015279,1162757512812113396,29853077199899183,11740904394197332703,8587783966167005500,13899175236895452732,5971733115353163004,17454865618180033971,1097034289780655917,4369318599013830458,17501054123198628555,6917605091441683485,11799679219684845124,4347994482942375738,14587967405993793806,3391333713884193523,17367916952042894282,1871191162958763821,18312444227545490400,1005137443569030445,11531593151643776714,17767845548783180571,17448103900222523437,3995715079109613613,16865404658101739796,9430419521769808095,14938241211104366066,11599600607743488963,14174451699830415243,18018804449912038115,17564745392250882093,4048166583424764578,629579582612414707]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_4 : List (List Nat) := [[w42,w5,w0,w1,w4,w2,w3,w32],[w5,w52,w0,w1,w4,w2,w3],[w5,w0,w1,w119,w4,w2,w3],[w5,w0,w78,w1,w4,w2,w3],[w18,w38,w0,w1,w4,w2,w3],[w18,w5,w21,w0,w1,w4,w2,w3],[w18,w45,w5,w0,w1,w4,w2,w3],[w18,w10,w5,w0,w1,w2,w3],[w18,w5,w23,w0,w1,w4,w2,w3],[w18,w5,w0,w1,w4,w2,w29,w3],[w18,w50,w5,w0,w1,w4,w2,w3],[w18,w5,w0,w15,w1,w4,w2,w3],[w18,w5,w0,w1,w4,w2,w6],[w18,w13,w5,w0,w1,w4,w2,w3],[w18,w13,w5,w0,w1,w4,w2],[w18,w5,w0,w1,w7,w2,w3],[w18,w42,w5,w0,w1,w4,w2,w3],[w94,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w73,w4,w2,w3],[w85,w5,w0,w1,w4,w2,w3],[w38,w5,w21,w0,w1,w4,w2,w3],[w45,w38,w5,w0,w1,w4,w2,w3],[w10,w38,w5,w0,w1,w2,w3],[w40,w38,w5,w0,w1,w4,w2,w3],[w38,w5,w0,w1,w4,w2,w29,w3],[w50,w38,w5,w0,w1,w4,w2,w3],[w38,w5,w0,w1,w4,w2,w3,w6],[w11,w38,w5,w0,w1,w4,w2,w3],[w38,w5,w0,w1,w7,w2,w3],[w38,w5,w0,w1,w4,w2,w3,w62],[w5,w21,w0,w189,w1,w4,w2,w3],[w124,w5,w21,w0,w1,w4,w2,w3],[w45,w5,w21,w1,w4,w2,w3],[w5,w21,w0,w1,w4,w36,w3],[w5,w0,w1,w4,w36,w3],[w5,w326,w0,w1,w4,w2,w3],[w5,w21,w0,w1,w4,w2,w3,w108],[w5,w0,w1,w4,w2,w3,w108],[w327,w5,w0,w1,w4,w2,w3],[w98,w5,w21,w0,w1,w4,w2,w3],[w98,w5,w0,w1,w4,w2,w3],[w5,w21,w23,w1,w4,w2,w3],[w5,w21,w0,w1,w4,w2,w3,w6],[w5,w21,w0,w4,w2,w3,w6],[w11,w5,w21,w0,w4,w2,w3],[w13,w5,w21,w0,w1,w4,w2,w3],[w45,w5,w328,w0,w1,w4,w2,w3],[w45,w329,w5,w0,w1,w4,w2,w3],[w330,w5,w0,w1,w4,w2,w3],[w45,w5,w0,w1,w4,w2,w3,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_4 : LevelN true s21_T 7 s21_d_7_4 := levelStep_fast (nl := 721) (nx := s21_x_6) (decHints s21_P 1097 [1405931297595600641,10511343385330786593,4927242019640810776,4227948633572564902,3371885700373816183,8659852110031389407,1815477426977276639,1004938888230211601,1953340960477994779,16120685392174479162,76948334264127920,14424450262940717409,3310903148658482982,7365482853896425960,16138699801035563008,5201078286669583024,16071427254076845553,17559780206935212434,1005308630616582445,6354001148943135035,10452671314198736656,9884822259912577759,13445828725986754881,12836045961182293180,13439550371465657533,15794421933651013117,15851752257087261500,10583193983388815323,17299394425338277362,16073568269347441586,16103517445430312338,17999677083931320210,1217992740069902893,7393054075099920764,2161681322468903168,42143262237744073,6561174641358482937,11736337945435214559,16815048969483687873,3312337636937903601,9261204595038521402,1359943041912654224,3313403439132571594,12838832113343061834,12646916494793242812,3679712988370750411,13598828805812337803,1085643568666704060,16077511166203586737,5345195114099703442,11736117831634989003,6498127718243213557,18042622973503873628,3311177463397841677,6634401707788302186,14249550707482685920,2162856606758717573,17616443407987596804,11736252045966084653,1953335778740224009,16121248330915477306,56908463340390576,9157578598723465658,17992126639512092672,12889168472589724205,16095894952346324464,3111413136238929826,3670715462047435807,14617046068805951324,2721243776931486885,11736324116519372226,14249896867914325822,10583419322251372789,17704458672231420354,7723093304034587841,3310201757316079361,9703618880688031627,3310173948736304564,12889233908773444763,4344738364891999738,17634867845825045084,8303546609812769581,10877817911069865803,3312596231454149451,6683895669614074937,3672058840758743855,18136804919394300166,12889104672647155777,16087626574079389948,7760375429175848370,16529713437983093471,3311891636009915121,16092863770764637931,16524539783005819074,16653843635629055843,6426059918029434353,3183471030107812575,6642234143250039519,432660513731834597,13161320994490220897,9670186587365466337,3311007173722930043,16946465619484794732,3009213294196581931,10491507924852744374,10428534697746825473,12732841793874569503,6305936242776994,4226080811245779809,7607111630978447222,5192072075100930998,14042054592518348651,9531911157880717674,7738933979456322082,7401784096653703275,3311288581417203816,13484421125660401564,16112063270907293170,13745794499532946114,16072553221664481835,13484853565254922706,17346756757601702623,18171448813629942829,15194964489547662047,16115337353395616438,15296707991683594130,12953160854520328369,836875643439833778,795761842312109838,804749193471775455,7071326978210474781,13131154463919596070,17883341958477014627,12948643734856907821,3312033384414363075,17367073330664705884,16971830537638177037,4675216505841127425,7729420969998513066,4267175988815430763,62015556]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_5 : List (List Nat) := [[w5,w0,w1,w4,w2,w3,w138],[w331,w5,w0,w1,w4,w2,w3],[w45,w5,w0,w1,w122,w4,w2,w3],[w5,w0,w1,w122,w4,w2,w3],[w45,w5,w0,w15,w1,w4,w2,w3],[w45,w5,w0,w4,w2,w3,w6],[w11,w45,w5,w0,w1,w4,w2,w3],[w11,w45,w5,w0,w4,w2,w3],[w10,w5,w0,w15,w1,w2,w3],[w10,w5,w0,w1,w2,w3,w6],[w11,w10,w5,w0,w1,w2,w3],[w13,w10,w5,w0,w1,w2,w3],[w5,w23,w0,w332,w1,w4,w2,w3],[w333,w5,w23,w0,w1,w4,w2,w3],[w40,w5,w23,w1,w4,w2,w3],[w5,w23,w0,w1,w121,w4,w2,w3],[w5,w0,w1,w121,w4,w2,w3],[w106,w5,w23,w0,w1,w4,w2,w3],[w106,w5,w0,w1,w4,w2,w3],[w5,w23,w0,w1,w4,w2,w3,w6],[w5,w23,w0,w1,w4,w2,w6],[w11,w5,w23,w0,w1,w4,w2,w3],[w13,w5,w23,w0,w1,w4,w2],[w40,w5,w190,w0,w1,w4,w2,w3],[w40,w191,w5,w0,w1,w4,w2,w3],[w40,w5,w0,w1,w120,w4,w2,w3],[w5,w0,w1,w120,w4,w2,w3],[w40,w5,w0,w107,w1,w4,w2,w3],[w5,w0,w107,w1,w4,w2,w3],[w40,w5,w0,w1,w4,w48,w3],[w5,w0,w1,w4,w48,w3],[w40,w5,w0,w15,w1,w4,w2,w3],[w40,w5,w0,w1,w4,w2,w6],[w40,w13,w5,w0,w1,w4,w2,w3],[w40,w13,w5,w0,w1,w4,w2],[w5,w0,w15,w1,w4,w2,w29,w3],[w5,w0,w4,w2,w29,w3,w6],[w11,w5,w0,w1,w4,w2,w29,w3],[w11,w5,w0,w4,w2,w29,w3],[w5,w0,w1,w7,w29,w3],[w5,w0,w1,w4,w2,w192,w3],[w334,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w4,w2,w3,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_5 : LevelN true s21_T 7 s21_d_7_5 := levelStep_fast (nl := 721) (nx := s21_x_6) (decHints s21_P 1055 [4251680945619942203,4262136171492260110,5131638234373274332,5268942463183094804,5149659097433486500,11363390186358281267,16126596367881765087,1188976379396042194,8924777631470972952,2893135633464851238,8591209044701102726,1097615035464135747,4881852380291659707,2630634531837396139,10583394450446266946,4805538861631452233,3311381250093366046,16097726113054358286,14043270982253392768,13247258840499611581,16347818355241891767,13602246223014526386,15551841412947540775,16104359847123935031,16192378959242852578,837874089794255284,10307345014891078367,12190678298748984823,15838260686449991643,3318007431788945356,801836511937946335,17934142399172950450,3399642480589610797,16086626944474102195,11795976492091167986,16085488134569905371,2246719026509624802,940754506373348107,4268005269307341627,16077619728832466189,15827538852285642226,17500824472567663820,7939269865784684722,13695282971612507003,13167279425868132838,6858404932499680758,273489082301477599,16109853247093661569,10530184634944960498,5232951839277693736,3225386419907244502,4692801337900605624,2251998018020835585,5200325239362561065,803402389462823354,12934583896975250475,4261074850491936243,7233404921283983974,4280242764923515430,14103852224835148814,13903892924363386365,3225386096256826123,13093580342476649096,3310993310434062512,12814577715381460975,18429537863495185328,12835544669799259437,2092813780372892448,15591658244488290091,2487713400120800179,9685983542915894152,7727383081143951208,17710318531760099102,14240627835845685309,9286251526823624177,16623511968069580468,7730059393544756720,1953340974104490562,16087129122498901818,4465233822137862130,2883393859615919968,6923739482029537643,17359043570336514527,8332136199753531181,17849570052993607223,6431208408350587184,5977789899696258553,10760669497299129077,17924113577545368543,2193786626037813243,5757107951682671327,12699580964139900528,8912894923663143653,279153074304058335,16819139259892602557,18204076407333134945,3139617099251015725,5583089778434861867,16103632984644771691,5192076874243100163,7753265895946051435,14993573807371063086,12878904580640731344,4961046979294505794,4806101851737660203,16472930629113723316,3693871454228793777,15254558212515250388,15914670487976670003,15914610421997018268,10444094741638221069,16108404568637147238,2751123996612114178,6319359419745989343,16090859976187523870,17515588709640618259,4465070777998004541,1188971257592407905,3527030817772597272,15314564776621144018,3583206859581153143,3953072579091294007,15886227180346260067,3310905153229688078,3139776067339819334,13410496432959808146,51073489794961]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_6 : List (List Nat) := [[w5,w0,w1,w4,w2,w188,w3],[w50,w5,w0,w1,w4,w2,w3,w6],[w50,w5,w0,w4,w2,w3,w6],[w11,w50,w5,w0,w4,w2,w3],[w50,w13,w5,w0,w1,w4,w2,w3],[w5,w0,w15,w1,w35,w4,w2,w3],[w0,w15,w1,w35,w4,w2,w3],[w0,w1,w35,w4,w2,w3],[w33,w5,w0,w15,w1,w4,w2,w3],[w33,w0,w15,w1,w4,w2,w3],[w33,w0,w1,w4,w2,w3],[w67,w5,w0,w15,w1,w4,w2,w3],[w67,w5,w0,w1,w4,w2,w3],[w11,w5,w0,w15,w4,w2,w3],[w5,w0,w15,w1,w4,w2,w97,w3],[w13,w5,w0,w15,w1,w4,w2],[w5,w0,w15,w1,w4,w2,w3,w6],[w5,w0,w15,w1,w4,w2,w6],[w5,w0,w15,w4,w2,w3,w6],[w5,w0,w15,w1,w7,w2,w3],[w5,w0,w15,w1,w4,w2,w3,w62],[w19,w5,w0,w1,w4,w2,w3,w6],[w19,w0,w1,w4,w2,w3,w6],[w19,w0,w1,w4,w2,w3],[w20,w5,w0,w1,w4,w2,w3,w6],[w20,w0,w1,w4,w2,w3,w6],[w20,w0,w1,w4,w2,w3],[w5,w8,w0,w1,w4,w2,w3,w6],[w5,w8,w0,w1,w4,w2,w3],[w5,w8,w1,w4,w2,w3,w6],[w5,w8,w1,w4,w2,w3],[w51,w5,w1,w4,w2,w3,w6],[w11,w5,w0,w1,w4,w2,w6],[w13,w5,w0,w4,w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_6 : LevelN true s21_T 7 s21_d_7_6 := levelStep_fast (nl := 721) (nx := s21_x_6) (decHints s21_P 1046 [733514997530948623,4681531460180571151,1992693749888071747,1084172284806508986,10465793873315708414,12878811380418819653,1432110564503040722,17411724670598820538,12878521130299666749,13276346286129364466,3690249289002070745,7411911909552907830,17429160277611798742,4464883191941798800,17794071754287202529,16347910458216219197,7052986618516207201,3816275383770965791,14299477627275478662,2162893161845566971,3327592552334343356,18142958576081814351,7766019909326782525,17664207781104649183,13591309599892726333,8212067339759723487,3816840127175225848,16111618625495757064,4466099713342306595,2262605688863848098,9710594991968398440,2292963288808170463,18070374775902907928,12442462784661683501,14501836733231194847,14303984977021217930,2584903661865131882,18071858847663996415,9808701427535516477,10101331238285133855,16103659446661413247,17524596206930362131,3737707406317011773,2886238235672317958,9377681294013173275,3737856279673469819,4845296178239323639,8000354886625726331,3737818783140506052,7390677343279975923,2467404907952684536,11762825492325671903,5699013140575620987,3737825117068576364,4464869205187694068,2584875137319886771,16374522219428265471,9057011204973911931,7329168243853116383,17611101902408266719,17610873652790680333,15784538642326099005,16107881147100164580,1006611551896503843,4936747395001278427,12744980503346798488,16090107456178757277,18240668705790751523,2862000260854256445,13420044358894727803,4023816335081580471,17857075847302954483,16110288411354407997,7889597893403196211,17851722616981169119,13475578502723581104,16097059091743970453,17961445881383089987,3311469804312831037,15194868427634858928,18009663994744266055,17594513522592891965,17430219946800243773,4901391891366278205,4905895487841621213,3320440813716132831,4959271335044076511,13988125664380572356,15188842685712343538,17613927736373730637,15948721815805018941,7295261377405229358,11124699956187468971,6043678133901935583,4465974201720061432,16110690630647508917,5247501794245737058,4465881078512672749,4464312173790622933,4463600033249228021,17096814540763294982,16088025816408129236,16081796354763866979,14142942060063098211,17781653811575844566,5680949655901269090,4464335233723004141,3381471311679493331,9184596632226753945,16120104880393115386,846945061605080131,3312713407133591051,2092778840962359294,1160068188862668587,1287760688347233776,5503925459755249852,12252902720815645732,12991128863807518579,12750498746455945696,835923703537774770,17637853140564781835,5063136264566325293,4464322039583163359,15437769010490564581,15077475563156341727,4663793962861061268,4807908444790023135,4464218685489312735,16088896309634746663,4465164958908151155,2092907386704150407,1382041117191244573,16112522641858027307,2130749977343052226,16115917904271367947,795898861384285043,4464352825906512340,804956027261064419,17983631810037882667,833412994947602237,7124642031318725643,17604082619690246044,5278980678631064893,13023050792086211358,5325293203297162331,17416658287819974070,16937462485123231671,593899445951787743,9502389240513605855,8571035203743793873,10966034193877779608,9359881962904608580,4]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_7 : List (List Nat) := [[w5,w0,w1,w7,w2,w3,w6],[w5,w0,w1,w57,w2,w3,w6],[w42,w5,w0,w1,w4,w2,w3,w6],[w5,w0,w1,w4,w61,w3,w6],[w14,w5,w0,w1,w4,w2,w3,w6],[w14,w5,w0,w1,w4,w3,w6],[w14,w5,w0,w1,w4,w3],[w11,w5,w335,w0,w1,w4,w2,w3],[w11,w336,w5,w0,w1,w4,w2,w3],[w11,w5,w123,w0,w1,w4,w2,w3],[w5,w123,w0,w1,w4,w2,w3],[w11,w5,w0,w1,w4,w2,w193,w3],[w11,w13,w5,w0,w1,w4,w2,w3],[w11,w13,w5,w0,w1,w4,w2],[w11,w13,w5,w0,w4,w2,w3],[w11,w5,w0,w1,w7,w2,w3],[w11,w42,w5,w0,w1,w4,w2,w3],[w13,w5,w337,w0,w1,w4,w2,w3],[w13,w338,w5,w0,w1,w4,w2,w3],[w13,w5,w109,w0,w1,w4,w2,w3],[w5,w109,w0,w1,w4,w2,w3],[w13,w5,w0,w1,w4,w2,w339,w3],[w13,w5,w0,w1,w7,w2,w3],[w13,w5,w0,w1,w4,w2,w3,w62],[w42,w5,w0,w1,w7,w3],[w5,w0,w340,w1,w4,w2,w3],[w341,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w112,w4,w2,w3],[w5,w0,w183,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_7 : LevelN true s21_T 7 s21_d_7_7 := levelStep_fast (nl := 721) (nx := s21_x_6) (decHints s21_P 765 [16131944436901808907,12872096795965632546,13309462170630897144,17789419068173204980,2355957840618710589,13380779293979446027,593899298226454009,1084004381878289375,17547113814199765932,8330310776260347965,12719255227698765683,18007130733375602864,6043624014259455037,13334607919172542281,5310909598409154368,3760985125769911881,1101210889676430132,17826337375986438332,3599317550289508157,7124414432405039987,17600441037212606367,12876964677807285565,4991403724680958649,3763243137340054341,10901441319878472479,17461545580652087732,16081583174330562109,15310470991546021507,11471965160276516674,10408626953685047547,4464267158138536927,6866813913254458549,7196631274889358832,8349465576144625480,4933761512568146254,9152720119315515455,512838264305732082,4583415572825608671,3312846551333438456,17490207115222114219,16081779168380660485,305669197312764825,11268294906555774100,4464864273433846022,4251681050944845559,1961333006759519803,7360168457891625742,10970205140482079547,12123116309314985019,4464303559405419835,17745987396809770516,16072236521506332633,17911027785153770994,18195632697337197629,1004512938875578512,16129710203321114380,12836306449201672384,17556073385938861555,593898116981696573,16078182656981547787,950609122648183842,16110288396539466719,15266503308747862147,8330507288482919347,353600710660275590,4794018310964939441,18411805353568648692,4930151869151885024,7714133208018330690,3693223785072030634,9502463733717565990,3981978183246822897,2480229175303818603,18044634669923950443,13489370738247283680,3314103290143618743,16210922254360567591,18123574689400566751,13247019511259715645,17830847650911974614,17574486343385815357,3680249161665056699,7879661021934087454,15123965316332466661,2177172127849397750,2526279701734945551,8591209044750357263,105790020613583715,11651298732337669136,16208705813646423923,7002521461881017463,2603841631417336129,11855575692944579371,12926513036336438043,1161310535419158393,15982648552445066480,7220245719051642736,125331315]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7 : List (List Nat) := (((s21_d_7_0 ++ s21_d_7_1) ++ (s21_d_7_2 ++ s21_d_7_3)) ++ ((s21_d_7_4 ++ s21_d_7_5) ++ (s21_d_7_6 ++ s21_d_7_7)))
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := (LevelN_append (LevelN_append (LevelN_append s21_l_7_0 s21_l_7_1) (LevelN_append s21_l_7_2 s21_l_7_3)) (LevelN_append (LevelN_append s21_l_7_4 s21_l_7_5) (LevelN_append s21_l_7_6 s21_l_7_7)))
def s21_x_7 := toC16 s21_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_7 : 314 = s21_d_7.length := by decide +kernel
def s21_d_8_0 : List (List Nat) := [[w9,w5,w0,w1,w4,w2,w3],[w9,w0,w1,w4,w2,w3],[w12,w5,w0,w1,w4,w2,w3],[w12,w0,w1,w4,w2,w3],[w31,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w24,w4,w2,w3],[w30,w5,w0,w1,w4,w2,w3],[w16,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w4,w2,w41,w3],[w58,w5,w0,w1,w4,w2,w3],[w17,w5,w0,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8_0 : LevelN true s21_T 8 s21_d_8_0 := levelStep_fast (nl := 314) (nx := s21_x_7) (decHints s21_P 886 [4544447786003857890,11682814737874889257,1239367669913834330,17439031036558296817,16295694782883172611,15487898810684890709,4585776435449319394,2442391545951990769,2453632704012427327,4545633359720751803,9579689692000763666,16337702828174996287,314970507560754769,12833882053802954496,6845474931104981537,3323725932218220549,6188509898549028592,16285044771161239646,17329616033574441039,4549169016365834775,13484487501448867872,16300761430613709346,5716185996762959951,1289470041345136122,12799511635275420222,1238896103481482001,1157770286760594929,1153238030258071280,72356735690477584,16999790005128488095,16991306298479787807,13429711338611848463,15451584200694505326,7493626526239350636,17437584951150034719,819599344798736363,143569696614908255,17356608755862538111,18123329049282478606,12979368641407541243,76486839107591679,17641149508916278523,348457772581662749,504406499778370314,12684390407778901763,3423579833292037631,16069679305378168760,1314517836089195009,1274977191096082194,17370719601044857115,17298345823002759577,72603080417350134,16069142614376513793,5497930808440406289,501253123159947647,1101463556274089804,5368086323423518536,17955654433460313932,17874667026101783698,2585243336198557981,1948370891274317856,2162572276183728560,11468119448607265247,6777638023619305227,892240569612373151,17348078172440915359,2157447219552137757,892046294025964610,16139201704689278454,12613655638466062369,3390105446588879600,1135503002997813441,2163274850738773495,16501663053094520291,6148314347382895409,2440675996082525522,12615459898660957711,3796309310164646642,3598855090363578942,446383037283033883,2690112633795895040,17831865414325851429,12905939058515219229,11753822693789180721,11457440111971202935,80078536516324924,16365611430683292133,12640194794330725877,1449579779721379383,12618555637842702817,11608891919091113464,72356662030201137,1157743820889200223,16068863158319583248,3390678923220207425,17421629337361301954,17422355607000194049,18104997584471994146,8046522143615618970,3392650818444451715,9350088012557644226,2249177848]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
def s21_d_8_1 : List (List Nat) := [[w5,w0,w1,w4,w2,w3,w32],[w18,w5,w0,w1,w4,w2,w3],[w38,w5,w0,w1,w4,w2,w3],[w5,w21,w0,w1,w4,w2,w3],[w45,w5,w0,w1,w4,w2,w3],[w10,w5,w0,w1,w2,w3],[w5,w23,w0,w1,w4,w2,w3],[w40,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w4,w2,w29,w3],[w50,w5,w0,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8_1 : LevelN true s21_T 8 s21_d_8_1 := levelStep_fast (nl := 314) (nx := s21_x_7) (decHints s21_P 759 [17789219756304296176,4380582834372346055,16085798639584398767,5899500820342306129,570998168734102,16114147516439786434,11897940735415941201,3318117043874684825,11741950960857239215,121773811771361839,3527758840983395082,1302171480979681280,1229871783940743647,1878477249549853151,17298344860479592211,72340173215432985,5712519122026303919,13599515240373615804,6268089138907384060,1138200122749602713,16073621268842552817,18186062628753742433,18099909396941228902,10347320289881869234,125202625347073,721264092924441055,216180491747962907,1143995612855201808,6649316316173780720,2258306679571689230,7430365201131763148,13817595350408689096,4321610522381200369,3672055680893580744,2245317667633201967,2193779742344156812,2743006593118626310,14194413038818419998,1998237237322391743,9358290199431459355,10342224293715558224,2158789741221780980,16310906324977312376,17973697404036587093,17384427954371748475,10313779836937623581,2428032955024289315,11238943165364001442,16084920506918212063,15705251402852738193,12671713463360180706,5791596380032540159,8727402759290863390,16509681331287396831,2443826126688829089,17978368672878616382,5899596893211800093,17429948866515372277,4364515649829968157,585065388815882270,499901617253774306,5899576857931817439,9725575698867312374,16108241283275858399,2427928050033816225,17429549467906482715,6044667556861567579,7646537817933805598,16509681331290643960,11105296759748686225,11664275726622908193,2160779903266061306,2457595068902712026,18022831669680354730,8054118796398637541,11115410676642933233,16355136493740039673,16109604087470693974,16509681331284538033,6788650731117153783,2160392872413038359,17524039533369352069,6148070257145865009,5412749385918520914,3689709363394456820,12944219690892145615,16100900229697188337,8083533285553568177,4187843331186053488,8334530252293387039,6111234592513947507,11166080898222388798,2185019420696990175,3985177581198712627,18054761374560417331,8184760]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
def s21_d_8_2 : List (List Nat) := [[w5,w0,w15,w1,w4,w2,w3],[w5,w0,w1,w4,w2,w3,w6],[w11,w5,w0,w1,w4,w2,w3],[w13,w5,w0,w1,w4,w2,w3],[w5,w0,w1,w7,w2,w3],[w5,w0,w1,w4,w2,w3,w62],[w42,w5,w0,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8_2 : LevelN true s21_T 8 s21_d_8_2 := levelStep_fast (nl := 314) (nx := s21_x_7) (decHints s21_P 649 [1006378025698521951,9004612111428425358,7790653143440998879,8891814164572272134,17379918167038556943,7052537089627116317,16103779294861784714,8897823958953519297,8898436792743082767,17762392503757550351,8870791347085655524,17886001285394461546,12817077098870361588,13970126590413077860,18166948872927989614,13479145109252979471,12916222543979411591,17617815614274531504,13902814505323852921,13704980516735859727,13122919331997687289,3251019613390598623,17315529064311935455,17601913887539551517,17343568937849940253,2159633299453746123,16104060762142513498,4776861113123731665,17585197350389856959,14977597914447721664,11439670664986414917,17346580767516346991,10429228158430220204,1966662492491596025,11068471024696430500,8372721531120312799,13615474448292503348,434001287385117657,17465588090744005087,12753718506644536861,14931301735692189094,4593946977033352828,17772594458756072433,4436641528130920327,10623724798996319518,17839285046020029433,4255299059186043165,4423583315619953628,12175054011313906646,2161111712271758861,4458033614363418558,5684070053163407662,4687998654835727857,2157771637173696703,4734649128489251887,17818279848582991131,10735244166197904352,17601650184998054763,12628970757089545652,18109500789704155383,15471069507844294173,4681137837706179300,17488004480759625835,13327524537169139740,16275970550802632580,16489070077095583227,2945634323598757249,17875314206081187646,2158125043441330698,2173956449724497685,14930310896074531498,16275917792809530163,3328698945912118781,16113912401333477327,11077436592034281745,3683470019153457807,16367582037702226719,8642934895642527989,1961944970188414766,3707556624197596067,2690081671381201719,17831896200651429157,12905939058515226397,13111074858144015153,4405047793630773727,3595422332817897566,16365609575810019827,4102249230999978869,56313971199795]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
def s21_d_8 : List (List Nat) := (s21_d_8_0 ++ (s21_d_8_1 ++ s21_d_8_2))
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := (LevelN_append s21_l_8_0 (LevelN_append s21_l_8_1 s21_l_8_2))
def s21_x_8 := toC16 s21_d_8
theorem s21_n_8 : 28 = s21_d_8.length := rfl
def s21_d_9 : List (List Nat) := [[w5,w0,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_9 : LevelN true s21_T 9 s21_d_9 := levelStep_fast (nl := 28) (nx := s21_x_8) (decHints s21_P 53 [5748550595104735023,17518469450295084021,17383793352343646184,3322285231585378227,12885909195040372559,5711676156970742241,6781108160725730809,3874687475]) s21_cfg s21_l_8 s21_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 10 := lowSearch s21_B s21_l_9 (by decide +kernel)

def T_raw : Nat := 18432328138375515983
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s21_T) (V := 12) (p0 := 0) (p1 := 4) (p2 := 6) (p3 := 7) (by decide +kernel) (by decide +kernel) s21_B (by change LowN true s21_R s21_T 10; exact s21_L) h hlt

end PEqualNP.Outside.V_meta_129656__k12

theorem PEqualNP.Outside.V_meta_129656__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432328138375515983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432328138375515983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129656__k12.upper, PEqualNP.Outside.V_meta_129656__k12.lower⟩

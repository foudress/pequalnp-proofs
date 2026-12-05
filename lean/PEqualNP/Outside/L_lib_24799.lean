import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24799
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig := if d = 0 then a &&& b else a ||| b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
theorem bin_comm (d : Nat) (a b : Sig) : bin d a b = bin d b a := by
  unfold bin; split <;> [exact BitVec.and_comm a b; exact BitVec.or_comm a b]
def LiveA (target : Sig) : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target} ∧ proper target
  | k + 1, t, S =>
    (∃ (u : Nat) (U : Finset Sig) (a : Sig), t = u + 1 ∧ S = insert a U ∧ proper a ∧
      neg a ∉ insert a U ∧ LiveA target k u (insert (neg a) U)) ∨
    (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧
      LiveA target k t (insert (bin d a b) U))
theorem LiveA.stop {target : Sig} (hp : proper target) : LiveA target 0 0 {target} := ⟨rfl, rfl, hp⟩
theorem LiveA.unary {target : Sig} {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
    (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)) :
    LiveA target (k + 1) (t + 1) (insert a U) :=
  Or.inl ⟨t, U, a, rfl, rfl, ha, hfresh, tail⟩
theorem LiveA.binary {target : Sig} {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)) :
    LiveA target (k + 1) t (insert a (insert b U)) :=
  Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem LiveA.ind {target : Sig} {motive : ∀ (k t : Nat) (S : Finset Sig), LiveA target k t S → Prop}
    (stop : ∀ (hp : proper target), motive 0 0 {target} (LiveA.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)),
      motive k t (insert (neg a) U) tail → motive (k + 1) (t + 1) (insert a U) (LiveA.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)),
      motive k t (insert (bin d a b) U) tail →
      motive (k + 1) t (insert a (insert b U)) (LiveA.binary hd ha hb hab hfresh tail))
    {k t : Nat} {S : Finset Sig} (h : LiveA target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary hd ha hb hab hf tail (ih tail)
private lemma liveA_proper {target k t S} (h : LiveA target k t S) : ∀ a ∈ S, proper a := by
  induction h using LiveA.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | unary ha hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma liveA_size {target k t S} (h : LiveA target k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.add_zero, Nat.zero_add, Nat.le_refl, and_self]
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) = (if d = 0 then bit i a && bit i b else bit i a || bit i b) := by
  unfold bin; split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin 0) one
  | .or => xs.foldr (bin 1) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def witnessA (w : List Sig) (z : Sig) : Prop :=
  (∃ a, a ∈ w ∧ proper a ∧ z = neg a) ∨
  (∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧ bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
private lemma bin_repA {w a b} (d : Nat) (hd : d < 2) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witnessA w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _⟩ := bin_laws a
  obtain ⟨_, _, _, _, _, _, b7, b8, b9, b10⟩ := bin_laws b
  have hd01 : d = 0 ∨ d = 1 := by omega
  by_cases he : a = b
  · subst b; left; rcases hd01 with rfl | rfl
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left; rcases hd01 with rfl | rfl
    · exact b7.symm ▸ rz
    · exact b8.symm ▸ hb
  · left; rcases hd01 with rfl | rfl
    · exact b9.symm ▸ hb
    · exact b10.symm ▸ ro
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left; rcases hd01 with rfl | rfl
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
  · left; rcases hd01 with rfl | rfl
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
  exact Or.inr (Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩)
private lemma neg_repA {w a} (ha : represented w a) : represented w (neg a) ∨ witnessA w (neg a) := by
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · exact Or.inl (by rw [neg_laws.1]; exact Or.inr (fun h => h.2 rfl))
  · exact Or.inl (by rw [neg_laws.2]; exact Or.inr (fun h => h.1 rfl))
  · exact Or.inr (Or.inl ⟨a, ham, hap, rfl⟩)
private lemma get_repA (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun hp => hp.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
private lemma gate_repA (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witnessA w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Nat) (hd : d < 2) :
      represented w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) ∨
      witnessA w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) := by
    have unit (v : Sig) : bin d v (if d = 0 then one else zero) = v := by
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact (bin_laws v).1
      · exact (bin_laws v).2.1
    cases l with
    | nil =>
      left; have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact Or.inr (fun hp => hp.2 rfl)
      · exact Or.inr (fun hp => hp.1 rfl)
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_repA w i)
      | cons j l =>
        cases l with
        | cons _ _ => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact bin_repA d hd (get_repA w i) (get_repA w j)
  rcases ho with rfl | rfl | rfl
  · exact prim 0 (by decide)
  · exact prim 1 (by decide)
  · cases l with
    | nil => exact Or.inl (by simp only [gv, List.map_nil, List.headD_nil, neg_laws.1]; exact Or.inr (fun hp => hp.2 rfl))
    | cons i _ => exact neg_repA (get_repA w i)
private lemma pull_gateA {target} {w : List Sig} {z : Sig} {k t S} (h : LiveA target k t S)
    (hz : represented w z ∨ witnessA w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ LiveA target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveA_proper h z hm
      rcases hz with hr | (⟨a, ha, pa, rfl⟩ | ⟨d, a, b, hd, ha, hb, pa, pb, hab, rfl⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · let U := S.erase (neg a)
        have ht : LiveA target k t (insert (neg a) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : neg a ∉ insert a U := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.unary pa hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; exact hu v hv⟩
      · let U := S.erase (bin d a b)
        have ht : LiveA target k t (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extractA {target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ LiveA target k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, Nat.zero_le _, LiveA.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_repA w g (legal g (List.mem_cons_self ..))
    obtain ⟨l, u, T, hl, hu, hT⟩ := pull_gateA ht rep hs
    exact ⟨l, u, T, by simp only [List.length_cons]; omega, hu, hT⟩
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some _ => rfl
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
      change bit i (bin 0 _ _) = (_ && _)
      rw [bit_bin]; simp only [ite_true]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (bin 1 _ _) = (_ || _)
      rw [bit_bin]; simp only [Nat.reduceEqDiff, ite_false]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil => change bit i (neg zero) = !false; rw [bit_neg, bit_zero]
    | cons _ _ => exact bit_neg _ _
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
def combine {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then fun r => a r && b r else fun r => a r || b r
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def AvailableA {R} (pool : List (Wire R)) (v : Wire R) : Prop := v ∈ pool ∨ Constant v
def supplyA {R} (pool xs : List (Wire R)) := ∀ a ∈ xs, AvailableA pool a
def ReachA {R} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c =>
    (∃ (bank : List (Wire R)) (a : Wire R), ReachA roots p bank ∧ AvailableA bank a ∧ c = inv a :: bank) ∨
    (∃ (d : Nat) (bank : List (Wire R)) (a b : Wire R), d < 2 ∧ ReachA roots p bank ∧
      AvailableA bank a ∧ AvailableA bank b ∧ c = combine d a b :: bank)
theorem ReachA.start {R} {roots : List (Wire R)} : ReachA roots 0 roots := rfl
theorem ReachA.one {R} {roots : List (Wire R)} {p bank a} (h : ReachA roots p bank)
    (ha : AvailableA bank a) : ReachA roots (p + 1) (inv a :: bank) :=
  Or.inl ⟨bank, a, h, ha, rfl⟩
theorem ReachA.two {R} {roots : List (Wire R)} {p bank a b} (d : Nat) (hd : d < 2) (h : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) : ReachA roots (p + 1) (combine d a b :: bank) :=
  Or.inr ⟨d, bank, a, b, hd, h, ha, hb, rfl⟩
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def RunA {R} (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs =>
    (∃ (ka : Bool) (a : Wire R) (rest : List (Wire R)), (a :: rest).Perm zs ∧
      RunA goal s (inv a :: kept ka a rest)) ∨
    (∃ (d : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), d < 2 ∧ (a :: b :: rest).Perm zs ∧
      RunA goal s (combine d a b :: kept ka a (kept kb b rest)))
theorem RunA.stop {R} {goal : Wire R} : RunA goal 0 [goal] := List.Perm.refl _
theorem RunA.perm {R} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : RunA goal s xs) : RunA goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    rcases h with ⟨ka, a, rest, q, h⟩ | ⟨d, ka, kb, a, b, rest, hd, q, h⟩
    · exact Or.inl ⟨ka, a, rest, q.trans p, h⟩
    · exact Or.inr ⟨d, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem RunA.one {R} {goal : Wire R} {s : Nat} {a : Wire R} {rest : List (Wire R)} (ka : Bool)
    (h : RunA goal s (inv a :: kept ka a rest)) : RunA goal (s + 1) (a :: rest) :=
  Or.inl ⟨ka, a, rest, List.Perm.refl _, h⟩
theorem RunA.two {R} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (d : Nat) (hd : d < 2) (ka kb : Bool)
    (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))) : RunA goal (s + 1) (a :: b :: rest) :=
  Or.inr ⟨d, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem RunA.ind {R} {goal : Wire R} {motive : ∀ s ws, RunA goal s ws → Prop}
    (stop : motive 0 [goal] RunA.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : RunA goal s xs), motive s xs h → motive s zs (RunA.perm p h))
    (one : ∀ {s a rest} (ka : Bool) (h : RunA goal s (inv a :: kept ka a rest)),
      motive s _ h → motive (s + 1) (a :: rest) (RunA.one ka h))
    (two : ∀ {s a b rest} (d : Nat) (hd : d < 2) (ka kb : Bool) (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (RunA.two d hd ka kb h))
    {s ws} (h : RunA goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h RunA.stop stop
  | succ s ih =>
    rcases h with ⟨ka, a, rest, p, h⟩ | ⟨d, ka, kb, a, b, rest, hd, p, h⟩
    · exact perm p (RunA.one ka h) (one ka h (ih h))
    · exact perm p (RunA.two d hd ka kb h) (two d hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem both_constant {R} {a b : Wire R} (d) (h : Constant a) (g : Constant b) : Constant (combine d a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; unfold combine; split <;> exact ⟨_, rfl⟩
theorem from_constant {R} (d) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : AvailableA bank a) (hb : AvailableA bank b) : AvailableA bank (combine d a b) := by
  unfold combine
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.false_and]⟩
    · simpa only [Bool.true_and] using hb
    · simpa only [Bool.false_or] using hb
    · exact Or.inr ⟨true, by funext x; simp only [Bool.true_or]⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.and_false]⟩
    · simpa only [Bool.and_true] using ha
    · simpa only [Bool.or_false] using ha
    · exact Or.inr ⟨true, by funext x; simp only [Bool.or_true]⟩
theorem availableA_cons {R} {bank v} (w : Wire R) (h : AvailableA bank v) : AvailableA (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id
theorem extend_oneA {R} (roots : List (Wire R)) {p bank a} (hp : ReachA roots p bank)
    (ha : AvailableA bank a) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (inv a) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a ≤ p + 1 + cost (inv a) := by
  classical
  by_cases c : Constant a
  · refine ⟨p, bank, hp, Or.inr (inv_constant c), fun _ h => h, ?_⟩
    simp only [cost, c, inv_constant c, ite_true]; omega
  · refine ⟨p + 1, _, ReachA.one hp ha, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, c, ite_false]; omega
theorem extend_twoA {R} (roots : List (Wire R)) {p bank a b} (d : Nat) (hd : d < 2) (hp : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (combine d a b) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine d a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant d c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant d ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ReachA.two d hd hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contractionA {R} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : RunA goal s ws) (roots : List (Wire R)) {p bank}
    (hp : ReachA roots p bank) (hs : supplyA bank ws) :
    ∃ q next, ReachA roots q next ∧ AvailableA next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using RunA.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supplyA bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @one s a rest ka _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_oneA roots hp (hs a (List.mem_cons_self ..))
    have ht : supplyA T (inv a :: kept ka a rest) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hh
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a rest ka
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons]
    omega
  | @two s a b rest d hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_twoA roots d hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supplyA T (combine d a b :: kept ka a (kept kb b rest)) := by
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
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = combine d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, combine]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase1 (a : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (U.erase a) else U.erase a) = U := by
  ext j; by_cases aa : a ∈ U
  · simp only [decide_eq_true aa, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2), fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨ha, hj⟩⟩
  · simp only [decide_eq_false aa, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun h => h.2, fun hj => ⟨fun ha => aa (ha ▸ hj), hj⟩⟩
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
theorem list_runA {T : Sig} {k t S} (h : LiveA T k t S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : RunA (observe T) k (v.map observe) := by
  classical
  induction h using LiveA.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact RunA.perm (eq.map _) RunA.stop
  | @unary k t U a ha fresh _ ih =>
    let rest := (U.erase a).toList
    let ka := decide (a ∈ U)
    let tail := kept ka a rest
    have er : rest.toFinset = U.erase a := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have nd := kept_nd ka a rest hr ar
    have ht : tail.toFinset = U := by
      change (kept ka a rest).toFinset = U
      rw [kept_fin, er]; exact kept_insert_erase1 a U
    have hf : neg a ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz))
    have progress := ih (neg a :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((neg a :: kept ka a rest).map observe) at progress
    rw [List.map_cons, map_kept, obs_neg] at progress
    have perm : (a :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ar, hr⟩) hv
      rw [List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2), fun h => h.elim Or.inl (fun hj => if ha' : j = a then Or.inl ha' else Or.inr ⟨ha', hj⟩)⟩
    exact RunA.perm (perm.map _) (RunA.one ka progress)
  | @binary k t U a b d hd ha hb hab fresh _ ih =>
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
      rw [kept_fin, kept_fin, er]; exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact RunA.perm (perm.map _) (RunA.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  apply bit_ext; intro r; rw [bit_table, bit_neg, bit_table]; rfl
theorem table_comb (d : Nat) (f g : Wire Row) : table (combine d f g) = bin d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_bin, bit_table, bit_table]; unfold combine; split_ifs <;> rfl
theorem availableA_rep {bank : List (Wire Row)} {a} (h : AvailableA bank a) : represented (bank.map table) (table a) := by
  rcases h with hm | ⟨b, rfl⟩
  · exact Or.inl (List.mem_map_of_mem hm)
  · right; intro hp
    cases b
    · exact hp.1 (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact hp.2 (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
theorem reachA_live_sub {roots : List (Wire Row)} {p bank}
    (h : ReachA roots p bank) {T k t S} (run : LiveA T k t S) (sub : ∀ a ∈ S, a ∈ bank.map table) :
    ∃ l u V, l ≤ p + k ∧ LiveA T l u V ∧ ∀ a ∈ V, a ∈ roots.map table := by
  induction p generalizing bank k t S with
  | zero => obtain rfl := h; exact ⟨k, t, S, by omega, run, sub⟩
  | succ p ih =>
    rcases h with ⟨bank', a, hr, ha, rfl⟩ | ⟨d, bank', a, b, hd, hr, ha, hb, rfl⟩
    · rw [List.map_cons, table_inv] at sub
      have rep := neg_repA (availableA_rep ha)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
    · rw [List.map_cons, table_comb] at sub
      have rep := bin_repA d hd (availableA_rep ha) (availableA_rep hb)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
theorem reachA_live {roots : List Sig} {p bank T} (hp : proper T)
    (h : ReachA (roots.map observe) p bank) (hit : AvailableA bank (observe T)) :
    ∃ k t S, k ≤ p ∧ LiveA T k t S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := availableA_rep hit
  rw [table_observe] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, u, V, hl, hr, hs⟩ := reachA_live_sub h (LiveA.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, u, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e] at hs; exact hs
theorem liveA_row_diff {T k t S} (h : LiveA T k t S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @unary k t U a ha hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · refine ⟨a, Finset.mem_insert_self .., fun aeq => hd (by rw [bit_neg, bit_neg, aeq])⟩
    · exact ⟨v, Finset.mem_insert_of_mem hu, hd⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd'⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), fun beq => hd' (by rw [bit_bin, bit_bin, aeq, beq])⟩
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd'⟩
theorem raw_requiredA {T k t S} (h : LiveA T k t S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := liveA_row_diff h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_diffA {T k t S} (h : LiveA T k t S) (ht0 : t = 0) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | unary _ _ _ _ => omega
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih ht0
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def LowerA (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (observe T) → L ≤ p
def ImpossibleA (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k t, k ≤ cap → ¬LiveA T k t S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossibleA {roots T L} (hp : proper T) (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : ImpossibleA T L roots.toFinset) : LowerA roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, t, S, hk, run, hs⟩ := reachA_live hp h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_requiredA run roots a hs r s hd iso
  by_contra! small
  exact noRun k t (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  cases b
  · exact hv.1 (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
  · exact hv.2 (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0; rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nbA (o a b : Nat) : Nat := bif Nat.beq o 0 then Nat.land a b else Nat.lor a b
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := fun hz => by
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nbA (o a b : Nat) : W (nbA o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  · unfold nbA; rw [nbeq h0]; simp only [Bool.cond_false, h0, ite_false]; exact tb_lor a b _
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_not (a : Nat) : W (Nat.xor full a) = neg (W a) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hf : full.testBit r.val = true := by revert r; decide +kernel
  rw [hf]; cases a.testBit r.val <;> rfl
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowNA (R : List Nat) (T L : Nat) : Prop := LowerA (rootsW R) (W T) L
def baseOKA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BasePA (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ (rootsW R).Nodup ∧ (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOKA_ok {T R E} (h : baseOKA T R E = true) : BasePA T R := by
  simp only [baseOKA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hT, hE⟩, hne⟩, nd⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; rw [bit_W, bit_W]
      have := h4 j hj; simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, nd, ess, ?_⟩
  cases R with
  | nil => exact False.elim (Bool.noConfusion hne)
  | cons i R =>
    obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
    exact ⟨fun hh => by rw [hh, bit_zero, bit_zero] at hd; exact hd rfl,
           fun hh => by rw [hh, bit_one, bit_one] at hd; exact hd rfl⟩
theorem lowOfA {T R E K} (hB : baseOKA T R E = true) (h : ImpossibleA (W T) K (rootsW R).toFinset) :
    LowNA R T (K + 1) := by
  have b := baseOKA_ok hB; exact lower_impossibleA b.2.2.2 b.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childOne (ws : List Sig) (a : Sig) (ka : Bool) : List Sig :=
  neg a :: kept ka a (ws.erase a)
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_stepA {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (oneStep : ws.length ≤ cap → ∀ a ∈ ws, ∀ ka, neg a ∉ ws → proper (neg a) →
      (childOne ws a ka).length ≤ cap → ImpossibleA T (cap - 1) (childOne ws a ka).toFinset)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      ImpossibleA T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    ImpossibleA T cap ws.toFinset := by
  classical
  intro k t hk h
  generalize he : ws.toFinset = S at h
  induction h using LiveA.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @unary k t U a ha hf tail _ =>
    have hsz := liveA_size (LiveA.unary ha hf tail)
    have hlen_ws : ws.length ≤ cap := by rw [← List.toFinset_card_of_nodup hn, he]; omega
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have fresh : neg a ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let rest := ws.erase a
    have er : rest.toFinset = ws.toFinset.erase a := erase_fin hn a
    have her : (insert a U).erase a = U.erase a := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨haj, hj⟩ => ⟨haj, hj.elim (fun h => absurd h haj) id⟩, fun ⟨haj, hj⟩ => ⟨haj, Or.inr hj⟩⟩
    have ke : (kept ka a rest).toFinset = U := by rw [kept_fin, er, he, her]; exact kept_insert_erase1 a U
    have rn : rest.Nodup := hn.erase _
    have ar : a ∉ rest := hn.not_mem_erase
    have nd : (childOne ws a ka).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)), kept_nd ka a _ rn ar⟩
    have eq : (childOne ws a ka).toFinset = insert (neg a) U := by change (neg a :: kept ka a rest).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childOne ws a ka).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact oneStep hlen_ws a am ka fresh hz len k t (by omega) (eq.symm ▸ tail)
  | @binary k t U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by rw [kept_fin, kept_fin, er, he, her]; exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h))), kept_nd ka a _ nk ax⟩
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k t (by omega) (eq.symm ▸ tail)
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidOneW (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig := W z :: kept ka (W a) (rest.map W)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidOneRaw (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat := z :: (bif ka then a :: rest else rest)
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidOneRaw_fin (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneRaw rest a z ka).map W).toFinset = (kidOneW rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidOneRaw_len (rest : List Nat) (a z : Nat) (ka : Bool) :
    (kidOneRaw rest a z ka).length = (kidOneW rest a z ka).length := by
  cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidOneRaw_nd {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (kidOneW rest a z ka).Nodup) :
    ((kidOneRaw rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidOneRaw rest a z ka).map W).toFinset.card = (kidOneW rest a z ka).length := by rw [kidOneRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidOneRaw_len]
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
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
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1; exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1.trans (i2 y (List.mem_cons_self ..)); exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelNA (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ImpossibleA (W T) k (s.map W).toFinset
theorem LevelNA_nil (T k) : LevelNA T k [] := fun _ h => by cases h
theorem LevelNA_append {T k D1 D2} (h1 : LevelNA T k D1) (h2 : LevelNA T k D2) : LevelNA T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h; exact h1 st h; exact h2 st h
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
theorem lowSearchA {R T E K W'} (hB : baseOKA T R E = true) (hI : LevelNA T K W')
    (h : W'.contains (R.map xN) = true) : LowNA R T (K + 1) := by
  apply lowOfA hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_inv {R S : Type} (rows : S → R) (a : Wire R) : restrictRows rows (inv a) = inv (restrictRows rows a) := rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (combine d a b) = combine d (restrictRows rows a) (restrictRows rows b) := by unfold combine; split_ifs <;> rfl
theorem restrict_runA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws) :
    RunA (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using RunA.ind with
  | stop => exact RunA.stop
  | perm p _ ih => exact RunA.perm (p.map _) ih
  | one ka _ ih => simp only [List.map_cons, restrict_kept, restrict_inv] at ih ⊢; exact RunA.one ka ih
  | two d hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact RunA.two d hd ka kb ih
theorem projected_boundA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : ReachA roots p bank) (hs : supplyA bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, ReachA roots q bs → AvailableA bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contractionA nc (restrict_runA rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceDA := Nat × Nat × List Nat
def SlicePropA (R : List Nat) (T : Nat) (s : SliceDA) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, AvailableA (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2, v ∈ R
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
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) : rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs; exact Nat.pow_lt_pow_right (by omega) hv6; decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) : (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) : (rowOf vs w r).testBit vs[j] = r.testBit j := by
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
        intro x hx; have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChkA (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && (tbF T q == tbF G r))
theorem mkSliceA {R T E R' E' G d L vs w} (_hB : baseOKA T R E = true) (hB' : baseOKA G R' E' = true)
    (hL : LowNA R' G L) (h : sliceChkA R T R' G d vs w = true) : SlicePropA R T (d, L, vs) := by
  have b' := baseOKA_ok hB'
  simp only [sliceChkA, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw64, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, AvailableA ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r; change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r; change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]; exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr ⟨w.testBit i, e⟩
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]; exact (hr r.val r.isLt).2
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · rw [obs]; exact observe_proper b'.2.2.2
  · rw [obs]; exact hL
def cn (d v : Nat) : Nat := let m := Nat.land v d; bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def nbPoolA (d o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else Nat.xor d a
def mkPoolA (d : Nat) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPoolA d (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PSA (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, AvailableA bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply, tb_land, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply, tb_xor, h, Bool.true_xor]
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
def avDA (P : List Nat) (m : Nat) : Bool := P.any (fun x => Nat.beq x m)
theorem avDA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avDA P (Nat.land v d)) = true) :
    AvailableA bank (RF f v) := by
  simp only [avDA, Bool.or_eq_true, List.any_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr ⟨false, rfl⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr ⟨true, rfl⟩
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
theorem pay_nbPoolA {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots bank p P} (o a b : Nat)
    (hr : ReachA roots p bank) (hP : PSA f bank P) (ha : AvailableA bank (RF f a)) (hb : AvailableA bank (RF f b)) :
    ∃ next, ReachA roots (p + 1) next ∧ PSA f next P ∧ AvailableA next (RF f (nbPoolA d o a b)) ∧ ∀ v, AvailableA bank v → AvailableA next v := by
  by_cases h0 : o = 0
  · subst h0; unfold nbPoolA; simp only [Nat.beq_refl, Bool.cond_true]
    have hn : RF f (Nat.land a b) = combine 0 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_land, combine, ite_true]
    refine ⟨_, ReachA.two 0 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
    rw [hn]; exact Or.inl (List.mem_cons_self ..)
  · by_cases h1 : o = 1
    · subst h1; unfold nbPoolA; rw [show Nat.beq 1 0 = false from rfl, Nat.beq_refl]; simp only [Bool.cond_false, Bool.cond_true]
      have hn : RF f (Nat.lor a b) = combine 1 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_lor, combine, show (1 : Nat) ≠ 0 by decide, ite_false]
      refine ⟨_, ReachA.two 1 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [hn]; exact Or.inl (List.mem_cons_self ..)
    · unfold nbPoolA; rw [nbeq h0, nbeq h1]; simp only [Bool.cond_false]
      refine ⟨_, ReachA.one hr ha, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [rf_xor dom]; exact Or.inl (List.mem_cons_self ..)
theorem getD_psA {f : Row → Row} {bank P} (hP : PSA f bank P) (i : Nat) : AvailableA bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr ⟨false, rf_zero⟩
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPoolA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots} (cs : List (Nat × Nat × Nat))
    {bank p P} (hr : ReachA roots p bank) (hP : PSA f bank P) :
    ∃ next, ReachA roots (p + cs.length) next ∧ PSA f next (mkPoolA d P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    obtain ⟨next, h1, h2, h3, _⟩ := pay_nbPoolA dom c.1 _ _ hr hP (getD_psA hP c.2.1) (getD_psA hP c.2.2)
    have hP' : PSA f next (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv; exact h2 v hv; rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨out, o1, o2⟩ := ih h1 hP'
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def cutRestA (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRestA d P vs (Nat.add acc 1)
    else if avDA P m then cutRestA d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEvalBinA (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avDA c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && (cb || avDA c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
def cutEvalNotA (k : Nat) (rest : List Nat) (a z : Nat) (ka : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (bif ka && ca then 1 else 0))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cutRestA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRestA d P l acc = some s0 →
      (∀ v ∈ l, AvailableA bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by simp only [cutRestA, Option.some.injEq] at h; exact ⟨(fun _ hv => by cases hv), by simp only [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRestA at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avDA P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [ha, Bool.or_true]); exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [hc, Bool.true_or]); exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]; simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢; omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with | nil => exact Nat.le_refl 0 | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka; simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kidOne_map (f : Row → Row) (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneW rest a z ka).map observe).map (restrictRows f) = RF f z :: kept ka (RF f a) (rest.map (RF f)) := by
  cases ka <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutPA (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ ReachA (roots.map observe) c.2.2.1 bank ∧ PSA f bank c.2.2.2 ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cutBin_sound {R T c k rest a b o ka kb} (hc : CutPA R T c) (ho : o < 2)
    (nd : (kidW rest a b (nbA o a b) ka kb).Nodup)
    (h : cutEvalBinA k rest a b (nbA o a b) ka kb c = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalBinA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1; set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nbA o a b) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avDA c.2.2.2 mb) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avDA c.2.2.2 mb); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (kb && !(cb || avDA c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nbA o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (nbA o a b)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        have hnb : RF f (nbA o a b) = combine o (RF f a) (RF f b) := by unfold RF; rw [W_nbA, obs_bin, restrict_comb]
        refine ⟨_, combine o (RF f a) (RF f b) :: bank, ReachA.two o ho hr (avDA_ok dom hP ha') (avDA_ok dom hP hb'),
          fun v hv => availableA_cons _ (hP v hv), hnb ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidW rest a b (nbA o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), AvailableA bank' v := fun v hv => by
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hkb rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka; exact kb' v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); exact kb' v hv
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nbA o a b)
    omega
theorem cutNot_sound {R T c k rest a ka} (hc : CutPA R T c)
    (nd : (kidOneW rest a (Nat.xor full a) ka).Nodup)
    (h : cutEvalNotA k rest a (Nat.xor full a) ka c = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ka).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalNotA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mz := Nat.land (Nat.xor full a) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + (bif ka && ca then 1 else 0)) =
        (sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (Nat.xor full a) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      rw [← hs0, e1, e2]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (Nat.xor full a)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨ha', hlt⟩ := h
        have hnot : RF f (Nat.xor full a) = inv (RF f a) := by unfold RF; rw [W_not, obs_neg, restrict_inv]
        refine ⟨_, inv (RF f a) :: bank, ReachA.one hr (avDA_ok dom hP ha'),
          fun v hv => availableA_cons _ (hP v hv), hnot ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidOneW rest a (Nat.xor full a) ka).map observe).map (restrictRows f)) := by
      rw [kidOne_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      cases ka
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kidOne_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (Nat.xor full a)
    omega
def mkCutA (Z : List SliceDA) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [])
  (s.1, s.2.1, c.2.length, mkPoolA s.1 (initPool s.1 s.2.2) c.2)
theorem cutsGoodA {R T} {Z : List SliceDA} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SlicePropA R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCutA Z), CutPA R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, []) ∈ Z := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PSA f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [])).1 (Z.getD q.1 (0, 0, [])).2.2) := fun v hv' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'; rw [rf_land dom]; exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPoolA_ok dom q.2 (ReachA.start (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCutA, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_neg (f : Row → Row) (a : Sig) : rename f (neg a) = neg (rename f a) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_neg]
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := fun a b h => by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h; change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b; rw [bit_rename, bit_rename, hr] at he; exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem liveA_rename {T k t S} (h : LiveA T k t S) (f : Row → Row) (onto : Function.Surjective f) :
    LiveA (rename f T) k t (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) := ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.image_singleton]; exact LiveA.stop (pp _ hp)
  | @unary k t U a ha hf _ ih =>
    have fresh : rename f (neg a) ∉ (insert a U).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_neg] at fresh ih ⊢
    exact LiveA.unary (pp _ ha) fresh ih
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact LiveA.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) = (Nat.land v (loM i)).testBit (shM i + r.val) := Nat.testBit_shiftRight (Nat.land v (loM i))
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
    apply bit_ext; intro r; have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'; exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_soundA {T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : ImpossibleA (W T) k ((s.map (permN l)).map W).toFinset) : ImpossibleA (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : ImpossibleA (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      ImpossibleA (W T) k (s.map W).toFinset := by
    intro l; induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : ImpossibleA (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' t' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := liveA_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' t' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s; rw [Nat.eq_of_beq_eq_true hT.2]; exact h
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
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb; exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x := Nat.mod_two_eq_zero_or_one x; have hmod_y := Nat.mod_two_eq_zero_or_one y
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
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide); omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0 <;> first | omega | exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2; have hd2 := Nat.div_add_mod (x + y) 2; omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0; rw [h1] at hadd; omega
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K; have hpos : 0 < 2 ^ K := Nat.two_pow_pos K; omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := Nat.eq_of_testBit_eq fun i => by
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  have he := and_sub_eq_xor v (2 ^ K - 1)
  change (2 ^ K - 1 - v).testBit i = _
  conv_lhs => rw [← allM_land_eq hv, show Nat.land (2 ^ K - 1) v = v &&& (2 ^ K - 1) from Nat.land_comm _ _]
  rw [he, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases v.testBit i <;> rfl
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := Nat.eq_of_testBit_eq fun idx => by
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]; cases hb : m.testBit idx; exact False.elim (h ⟨idx, hlt, hb⟩); rfl
    · simp only [hlt, decide_false]; exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, _, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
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
  | 0, _, _, _, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]; rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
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
        cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft]
        simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]; change (2 ^ N - 1).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt; refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft, Nat.succ_mul]
      rw [decide_eq_true (by omega : i' * N + N + j ≥ N), Bool.true_and, show i' * N + N + j - N = i' * N + j by omega]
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
      rw [h2, Bool.or_false]; cases w.testBit q <;> rfl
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
theorem killMaskU_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' _ run
  obtain ⟨v, hv, hne'⟩ := liveA_row_diff run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  apply hne'; rw [bit_W, bit_W]; exact hcov i j hi hj x hx (eidx.symm ▸ htb)
theorem killMaskM_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (nd : (l.map W).Nodup) (htight : l.length = k + 1)
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' hk run
  have hsz := (liveA_size run).2
  rw [List.toFinset_card_of_nodup nd, List.length_map, htight] at hsz
  have ht0 : t' = 0 := by omega
  obtain ⟨v, hv, hvp, hvq⟩ := mono_row_diffA run ht0 (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hvp hvq
  have hwx := hcov i j hi hj x hx (eidx.symm ▸ htb)
  simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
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
      · rcases ih hb hx with h | h; rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..); exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h; exact Or.inr (List.mem_cons_self ..); exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h; cases h; exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with | some blk => nth blk (Nat.mod i 16) | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev TabsA := List CutV × List (List Nat) × List Nat × List Nat
def TabsA.cuts (t : TabsA) : List CutV := t.1
def TabsA.perms (t : TabsA) : List (List Nat) := t.2.1
def TabsA.mts (t : TabsA) : List Nat := t.2.2.1
def TabsA.xts (t : TabsA) : List Nat := t.2.2.2
def hintOKBinA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalBinA k rest a b z ka kb c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def hintOKNotA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a z : Nat) (ka : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalNotA k rest a z ka c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidOneRaw rest a z ka
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
-- Each wire info entry: (w, uw, vw, vwM, kwU, kwM)
abbrev WIA := Nat × Nat × Nat × Nat × Nat × Nat
def suffOrA : List WIA → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, _, ku, km) :: ws => match suffOrA ws with
    | [] => [(ku, km)]
    | (su, sm) :: sfs => (Nat.lor ku su, Nat.lor km sm) :: (su, sm) :: sfs
def chkBrBinA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlen (Nat.add (bl ka) (bl kb))
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
def chkOpKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let mU0 := Nat.lor kRestU kzU
  let mM0 := Nat.lor kRestM kzM
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false false mU0 mM0 hs3
def pairKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let z0 := Nat.land a b
  match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
    else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z0 kaU kaM kbU kbM kRestU kRestM
      (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => none
  | some hs1 =>
  let z1 := Nat.lor a b
  if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
  else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z1 kaU kaM kbU kbM kRestU kRestM
    (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) (Nat.land (Nat.lor ua ub) (Nat.land vaM vbM)) prefWs bsWs hs1
def goBKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM : Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, vbM, kbU, kbM) :: bs, _ :: bsWs, _ :: sfs, prefU, prefM, hs =>
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    match pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM b ub vb vbM kbU kbM (Nat.lor prefU sfU) (Nat.lor prefM sfM) prefWs bsWs hs with
    | none => none
    | some hs' => goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefU kbU) (Nat.lor prefM kbM) hs'
  | _, _, _, _, _, hs => some hs
def goAKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, vaM, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    match goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs as asWs sfs prefU prefM hs with
    | none => none
    | some hs' => goAKA allM T k rlen n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def chkBrNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a z : Nat) (ka : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlenU (bl ka)
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
def goNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, _, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    let z := Nat.xor full a
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    let kRestU := Nat.lor prefU sfU
    let kRestM := Nat.lor prefM sfM
    match (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
      else
        let kzU := kaU
        let kzM := Nat.land (Nat.sub allM ua) va
        let mU0 := Nat.lor kRestU kzU
        let mM0 := Nat.lor kRestM kzM
        match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z true (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs with
        | none => none
        | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z false mU0 mM0 hs1) with
    | none => none
    | some hs' => goNotA allM T k rlenU n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def mkWIA (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : WIA :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vwM := Nat.sub allM vw
  (w, uw, vw, vwM, Nat.xor uw vw, Nat.land uw vwM)
def stOKA (T : Nat) (k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWIA blkM pow2N repM allM PM QM)
    let sfs := suffOrA winfo
    match goAKA allM T k (s.length - 2) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs with
    | none => none
    | some hs1 =>
      if Nat.blt (Nat.add k 1) s.length then some hs1
      else goNotA allM T k (s.length - 1) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs1
def levelLoopA (T k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOKA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx s hs with
    | none => false
    | some hs' => levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx ss hs'
abbrev TabsPA (R : List Nat) (T : Nat) (t : TabsA) : Prop :=
  (∀ c ∈ t.cuts, CutPA R T c) ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOKA (T : Nat) (t : TabsA) : Bool :=
  t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsPA {R T t} (hc : ∀ c ∈ t.cuts, CutPA R T c) (h : tabsRestOKA T t = true) : TabsPA R T t := by
  simp only [tabsRestOKA, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1, h.1.2, h.2⟩
theorem nodup_map_permN (l : List Nat) (hl : ∀ j ∈ l, j < 5) (xs : List Nat) (h : (xs.map W).Nodup) :
    ((xs.map (permN l)).map W).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, ⟨z, hz, eq1⟩, eq2⟩ => h.1 ⟨z, hz, permN_inj l hl (eq1 ▸ eq2)⟩, ih h.2⟩
theorem hintBin_soundA {R T t k next o rest a b ja jb i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (ho : o < 2) (nk : (kidW rest a b (nbA o a b) ja jb).Nodup)
    (hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a b (nbA o a b) ja jb i = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ja jb).toFinset := by
  unfold hintOKBinA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidRaw rest a b (nbA o a b) ja jb, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidRaw rest a b (nbA o a b) ja jb).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidRaw_nd nk)
        have hcard : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutBin_sound (ht.1 c (get16_mem hc1)) ho nk hi
theorem hintNot_soundA {R T t k next rest a ja i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (nk : (kidOneW rest a (Nat.xor full a) ja).Nodup)
    (hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a (Nat.xor full a) ja i = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ja).toFinset := by
  unfold hintOKNotA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidOneRaw rest a (Nat.xor full a) ja, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidOneRaw rest a (Nat.xor full a) ja).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidOneRaw_nd nk)
        have hcard : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidOneRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutNot_sound (ht.1 c (get16_mem hc1)) nk hi
def WInvA (P Q : List Nat) (x : WIA) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.2.2 < 2 ^ (P.length * Q.length) ∧ x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = x.1.testBit Q[j] ∧
    x.2.2.2.1.testBit (i * Q.length + j) = !(x.1.testBit Q[j]) ∧
    x.2.2.2.2.1.testBit (i * Q.length + j) = (x.1.testBit P[i] != x.1.testBit Q[j]) ∧
    x.2.2.2.2.2.testBit (i * Q.length + j) = (x.1.testBit P[i] && !(x.1.testBit Q[j]))
def KMaskCovA (P Q : List Nat) (mU mM : Nat) (l : List Nat) : Prop :=
  mU < 2 ^ (P.length * Q.length) ∧ mM < 2 ^ (P.length * Q.length) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mU.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mM.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true)
theorem kmCovA_zero (P Q : List Nat) : KMaskCovA P Q 0 0 [] :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, (fun _ _ _ _ _ hw => by cases hw), (fun _ _ _ _ _ hw => by cases hw)⟩
theorem kmCovA_lor {P Q u1 m1 u2 m2 l1 l2} (h1 : KMaskCovA P Q u1 m1 l1) (h2 : KMaskCovA P Q u2 m2 l2) :
    KMaskCovA P Q (Nat.lor u1 u2) (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, Nat.or_lt_two_pow h1.2.1 h2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.1 i j hi hj w hw hm.1; exact h2.2.2.1 i j hi hj w hw hm.2
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.2 i j hi hj w hw hm.1; exact h2.2.2.2 i j hi hj w hw hm.2
theorem kmCovA_single {P Q x} (hx : WInvA P Q x) : KMaskCovA P Q x.2.2.2.2.1 x.2.2.2.2.2 [x.1] := by
  refine ⟨hx.2.2.2.1, hx.2.2.2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.1; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.2; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
theorem wInvA_mk (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    WInvA P Q (mkWIA (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) (mkRep Q.length P.length)
      (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) (P.map (Nat.pow 2)) (Q.map (Nat.pow 2)) w) := by
  unfold mkWIA; dsimp only
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vwM := Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hvwM : vwM < 2 ^ (M * N) := sub_allM_lt
  refine ⟨huw, hvw, hvwM, Nat.xor_lt_two_pow huw hvw, Nat.and_lt_two_pow _ hvwM, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by rw [mul_mkRep_tb N M _ (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt : i * N + j < M * N := calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
    _ = (i + 1) * N := by rw [Nat.succ_mul]
    _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etvM : vwM.testBit (i * N + j) = !(w.testBit Q[j]) := by change (Nat.sub (2 ^ (M * N) - 1) vw).testBit (i * N + j) = _; rw [sub_allM_tb hvw hlt, etv]
  refine ⟨etu, etv, etvM, ?_, ?_⟩
  · rw [tb_xor, etu, etv]
  · rw [tb_land, etu, etvM]
theorem suffOrA_ok (P Q : List Nat) : ∀ (ws : List WIA), (∀ x ∈ ws, WInvA P Q x) →
    KMaskCovA P Q ((suffOrA ws).headD (0, 0)).1 ((suffOrA ws).headD (0, 0)).2 (ws.map Prod.fst)
  | [], _ => kmCovA_zero P Q
  | x :: xs, hxs => by
    have ih := suffOrA_ok P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCovA_single (hxs x (List.mem_cons_self ..))
    unfold suffOrA
    cases hs : suffOrA xs with
    | nil =>
      rw [hs] at ih; simp only [List.headD_nil] at ih ⊢
      have hl1 : Nat.lor x.2.2.2.2.1 0 = x.2.2.2.2.1 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      have hl2 : Nat.lor x.2.2.2.2.2 0 = x.2.2.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hl1, ← hl2, ← List.singleton_append]
      exact kmCovA_lor hx ih
    | cons sf tl =>
      rw [hs] at ih; simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCovA_lor hx ih
theorem kzA_cov {P Q : List Nat} {z kzU kzM : Nat}
    (hu : kzU < 2 ^ (P.length * Q.length)) (hm : kzM < 2 ^ (P.length * Q.length))
    (hb : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kzU.testBit (i * Q.length + j) = (z.testBit P[i] != z.testBit Q[j]) ∧
      kzM.testBit (i * Q.length + j) = (z.testBit P[i] && !(z.testBit Q[j]))) :
    KMaskCovA P Q kzU kzM [z] := by
  refine ⟨hu, hm, fun i j hi hj w hw h0 => ?_, fun i j hi hj w hw h0 => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).1; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).2; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem kidOneW_append_fin (rest : List Nat) (a z : Nat) (ja : Bool) :
    ((rest ++ z :: kept ja a []).map W).toFinset = (kidOneW rest a z ja).toFinset := by
  ext v; cases ja <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_assoc]
theorem impossibleA_zero_ne {T z : Nat} (hT : T < 2 ^ 64) (hz : z < 2 ^ 64) (hne : z ≠ T) :
    ImpossibleA (W T) 0 ([W z]).toFinset := by
  intro k t hk run
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨_, hset, _⟩ := run
  have hmem : W z ∈ ({W T} : Finset Sig) := hset ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
  exact hne (W_inj hz hT (Finset.mem_singleton.mp hmem))
theorem chkBrBinA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (hz_lt : nbA o a b < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ho : o < 2) (nk : (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).Nodup)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset)
    (hbr : chkBrBinA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a b (nbA o a b) ja jb mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  unfold chkBrBinA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb)))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hintBin_soundA ht hn ho nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidRaw (prefWs ++ bsWs) a b (nbA o a b) ja jb).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> cases jb <;> simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidRaw_fin]
      refine killMaskM_sound (kidRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hintBin_soundA ht hn ho nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + (bl ja + bl jb) = 0 := by
          have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (nbA o a b) T0
        · have hne : nbA o a b ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hjb : jb = false := by cases jb; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja hjb; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem chkOpKillA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat} {prefWs bsWs hs hs' : List Nat}
    (hT0 : T0 < 2 ^ 64) (ht : TabsPA R T0 t) (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k) (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nbA o a b) ∉ s.map W)
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hka : KMaskCovA t.mts t.xts kaU kaM [a]) (hkb : KMaskCovA t.mts t.xts kbU kbM [b])
    (hkz : KMaskCovA t.mts t.xts kzU kzM [nbA o a b])
    (hchk : chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      a b (nbA o a b) kaU kaM kbU kbM kRestU kRestM kzU kzM prefWs bsWs hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  set z := nbA o a b
  have hz_lt : z < 2 ^ 64 := by
    dsimp only [z, nbA]; cases Nat.beq o 0
    · exact Nat.or_lt_two_pow ha_lt hb_lt
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha_lt
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by cases jb; exact ndp.1.2; simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨fun hm => hfresh ((hperm.map W).mem_iff.mp ?_), kept_nd ja _ _ n1 n2⟩
    rcases mem_kept hm with h | h; rw [h]; exact List.mem_cons_self ..
    rcases mem_kept h with h | h; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  unfold chkOpKillA at hchk; dsimp only at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1; set n0 := t.cuts.length; set nl := next.length
  set cuts := toC16 t.cuts; set nx := toC16 next
  set mU0 := Nat.lor kRestU kzU; set mM0 := Nat.lor kRestM kzM
  cases h1 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (kmCovA_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKillA_ok {R : List Nat} {T : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM o : Nat} {ja jb : Bool} {prefWs bsWs hs hs_out : List Nat}
    (hT : T < 2 ^ 64) (ht : TabsPA R T t) (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInvA t.mts t.xts (a, ua, va, vaM, kaU, kaM)) (hb : WInvA t.mts t.xts (b, ub, vb, vbM, kbU, kbM))
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hfresh : W (nbA o a b) ∉ s.map W) (hnot0 : W (nbA o a b) ≠ zero) (hnot1 : W (nbA o a b) ≠ one)
    (hpk : pairKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      s a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM prefWs bsWs hs = some hs_out) :
    ImpossibleA (W T) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kzU kzM hkz hchk =>
    chkOpKillA_ok hT ht hn ndW ho hperm hfit ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 hfresh hkR (kmCovA_single ha) (kmCovA_single hb) (kzU := kzU) (kzM := kzM) hkz (hs := hs1) (hs' := hs2) hchk
  have hau := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).1
  have hav := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.1
  have havM := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.2.1
  have hbu := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).1
  have hbv := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.1
  have hbvM := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.2.1
  dsimp only at hau hav havM hbu hbv hbvM
  unfold pairKillA at hpk; dsimp only at hpk
  cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
      else chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
        a b (Nat.land a b) kaU kaM kbU kbM kRestU kRestM
        (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => rw [hr0] at hpk; cases hpk
  | some hs1 =>
    rw [hr0] at hpk; dsimp only at hpk
    have ho01 : o = 0 ∨ o = 1 := by omega
    rcases ho01 with rfl | rfl
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
      have hkz := kzA_cov (z := nbA 0 a b) (kzU := Nat.xor (Nat.land ua ub) (Nat.land va vb))
        (kzM := Nat.land (Nat.land ua ub) (Nat.lor vaM vbM))
        (Nat.xor_lt_two_pow (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1))
        (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.2.1 hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_land, tb_land, tb_land, tb_land, tb_lor, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.land a b).testBit _ != (Nat.land a b).testBit _)) ∧ (_ = ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
        rw [tb_land, tb_land]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs hs1 _ _ hkz hr0
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
      have hkz := kzA_cov (z := nbA 1 a b) (kzU := Nat.xor (Nat.lor ua ub) (Nat.lor va vb))
        (kzM := Nat.land (Nat.lor ua ub) (Nat.land vaM vbM))
        (Nat.xor_lt_two_pow (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1))
        (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow vaM hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_lor, tb_lor, tb_land, tb_lor, tb_land, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.lor a b).testBit _ != (Nat.lor a b).testBit _)) ∧ (_ = ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
        rw [tb_lor, tb_lor]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs1 hs_out _ _ hkz hpk
theorem goBKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} {a ua va vaM kaU kaM : Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRestU kRestM : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCovA P Q kRestU kRestM (pW ++ bW) ∧
      pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 kRestU kRestM pW bW hs' = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInvA P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goBKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hpk_eq : pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 (Nat.lor prefU sf.1) (Nat.lor prefM sf.2) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem goAKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goAKA allM T k rlen n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        cases hbk0 : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (sf :: sfs) prefU prefM hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (suffOrA tl) prefU prefM hs = some hs1 := by rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAKA allM T k rlen n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem chkBrNotA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a : Nat} {ja : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (ha_lt : a < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (nk : (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).Nodup)
    (rlen_eq : s.length - 1 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + bl ja ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset)
    (hbr : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 1)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a (Nat.xor full a) ja mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset := by
  have hz_lt : Nat.xor full a < 2 ^ 64 := Nat.xor_lt_two_pow (by decide : full < 2 ^ 64) ha_lt
  unfold chkBrNotA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 1) (bl ja)) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 1) (bl ja))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
        · rw [hi] at hbr; cases hbr
        · exact hintNot_soundA ht hn nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidOneRaw (prefWs ++ bsWs) a (Nat.xor full a) ja).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> simp only [kidOneRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidOneRaw_fin]
      refine killMaskM_sound (kidOneRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidOneRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
          · rw [hi] at hbr; cases hbr
          · exact hintNot_soundA ht hn nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + bl ja = 0 := by have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (Nat.xor full a) T0
        · have hne : Nat.xor full a ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem goNotA_ok {allM T k rlenU n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goNotA allM T k rlenU n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
      (x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
      (if Nat.beq (Nat.xor full x.1) 0 || Nat.beq (Nat.xor full x.1) full || mem1 (Nat.xor full x.1) s then some hs'
       else
         let kzU := x.2.2.2.2.1
         let kzM := Nat.land (Nat.sub allM x.2.1) x.2.2.1
         let mU0 := Nat.lor kRU kzU
         let mM0 := Nat.lor kRM kzM
         match chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) true (Nat.lor mU0 x.2.2.2.2.1) (Nat.lor mM0 x.2.2.2.2.2) hs' with
         | none => none
         | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) false mU0 mM0 hs1) = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goNotA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hstep : (if Nat.beq (Nat.xor full hd.1) 0 || Nat.beq (Nat.xor full hd.1) full || mem1 (Nat.xor full hd.1) s then some hs
            else
              let kzU := hd.2.2.2.2.1
              let kzM := Nat.land (Nat.sub allM hd.2.1) hd.2.2.1
              let mU0 := Nat.lor (Nat.lor prefU sf.1) kzU
              let mM0 := Nat.lor (Nat.lor prefM sf.2) kzM
              match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) true (Nat.lor mU0 hd.2.2.2.2.1) (Nat.lor mM0 hd.2.2.2.2.2) hs with
              | none => none
              | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) false mU0 mM0 hs1) with
        | none => rw [hstep] at hgo; cases hgo
        | some hs1 =>
          rw [hstep] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hstep⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goNotA allM T k rlenU n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hst'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' x hx
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hst'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem stStepA {R T E t k next s hs hs_out} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (h : stOKA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) s hs = some hs_out) :
    ImpossibleA (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOKA_ok hB
  unfold stOKA at h; dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWIA (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInvA t.mts t.xts x := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact wInvA_mk t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    cases hgoA : goAKA (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) s [] winfo s (suffOrA winfo) 0 0 hs with
    | none => rw [hgoA] at h; cases h
    | some hs1 =>
      rw [hgoA] at h; dsimp only at h
      rw [allM_eq] at hgoA h
      apply enum_stepA ndW hTm
      · intro hlen_ws a' ha' ka fresh hprop hlen
        rw [List.length_map] at hlen_ws
        have hblt_f : Nat.blt (Nat.add k 1) s.length = false := Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
        simp only [hblt_f, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        rw [← hfst] at ham
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hstep⟩ :=
          goNotA_ok winfo s [] 0 0 hs1 hs_out hfst.symm hwinfo (kmCovA_zero t.mts t.xts) h xa hxa
        rw [hfst, List.nil_append, exa] at hperm
        rw [exa] at hstep
        have hns := not_skip_of (W_not a ▸ hprop.1) (W_not a ▸ hprop.2) (W_not a ▸ fresh)
        simp only [hns, Bool.false_eq_true, ↓reduceIte] at hstep
        have hxa' : WInvA t.mts t.xts (a, xa.2.1, xa.2.2.1, xa.2.2.2.1, xa.2.2.2.2.1, xa.2.2.2.2.2) := exa ▸ hwinfo xa hxa
        have hkz : KMaskCovA t.mts t.xts xa.2.2.2.2.1 (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1) [Nat.xor full a] := by
          refine kzA_cov hxa'.2.2.2.1 (Nat.and_lt_two_pow _ hxa'.2.1) fun i j hi hj => ?_
          have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
          have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
          simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
          have hfp : full.testBit t.mts[i] = true := by
            have := bit_W ⟨t.mts[i], hpi.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hfq : full.testBit t.xts[j] = true := by
            have := bit_W ⟨t.xts[j], hqj.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hlt_ij : i * t.xts.length + j < t.mts.length * t.xts.length :=
            calc i * t.xts.length + j < i * t.xts.length + t.xts.length := Nat.add_lt_add_left hj _
              _ = (i + 1) * t.xts.length := by rw [Nat.succ_mul]
              _ ≤ t.mts.length * t.xts.length := Nat.mul_le_mul_right _ hi
          have hinv := hxa'.2.2.2.2.2.2 i j hi hj
          rw [tb_land, sub_allM_tb hxa'.1 hlt_ij, hinv.1, hinv.2.1, hinv.2.2.2.1, tb_xor, tb_xor, hfp, hfq]
          exact ⟨by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl,
                 by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl⟩
        have rp : ((s.map W).erase (W a)).Perm ((pW ++ bW).map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have rlen_eq : s.length - 1 = (pW ++ bW).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
        have lenr : ((s.map W).erase (W a)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
        have fits : (pW ++ bW).length + bl ka ≤ k := by
          have h' := hlen; unfold childOne at h'
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
        have ndp : ((a :: (pW ++ bW)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (kidOneW (pW ++ bW) a (Nat.xor full a) ka).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => (W_not a ▸ fresh) ((hperm.map W).mem_iff.mp ?_), kept_nd ka _ _ ndp.2 ndp.1⟩
          rcases mem_kept hm with h' | h'; rw [h']; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ h'
        rw [Nat.add_sub_cancel]
        have heq : (childOne (s.map W) (W a) ka).toFinset = (kidOneW (pW ++ bW) a (Nat.xor full a) ka).toFinset := by
          unfold childOne kidOneW; rw [W_not]; ext v; cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [heq]
        cases h1 : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 1) t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) pW bW a (Nat.xor full a) true
            (Nat.lor (Nat.lor kRU xa.2.2.2.2.1) xa.2.2.2.2.1) (Nat.lor (Nat.lor kRM (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1)) xa.2.2.2.2.2) hs' with
        | none => rw [h1] at hstep; cases hstep
        | some hs2 =>
          rw [h1] at hstep; dsimp only at hstep
          cases ka
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (kmCovA_lor hkR hkz) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) false) hstep
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (by have hc := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_single hxa'); rwa [List.append_assoc] at hc) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) true) h1
      · intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
        have hac : a ≠ c := fun h => hab (by rw [h])
        rw [← hfst] at ham hcm
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨xc, hxc, exc⟩ := List.mem_map.mp hcm
        have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
        have hpairs := goAKA_ok winfo s [] 0 0 hs hs1 hfst.symm hwinfo (kmCovA_zero t.mts t.xts) hgoA xa hxa xc hxc hne_xc
        rw [Nat.add_sub_cancel]
        rcases hpairs with ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hkR (W_nbA d a c ▸ fresh) (W_nbA d a c ▸ hprop.1) (W_nbA d a c ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nbA d a c) ka kb).toFinset := by
            unfold childTwo kidW; rw [W_nbA]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
          rw [e]; exact r
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e := ((List.Perm.swap _ _ _).trans hperm).map W
            have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have hW : W (nbA d c a) = bin d (W a) (W c) := by rw [W_nbA, bin_comm]
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nbA d c a) kb ka).toFinset := by
            unfold childTwo kidW; rw [W_nbA, bin_comm]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
          rw [e]; exact r
theorem levelLoopA_ok {R T E t k next} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoopA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) Ws hs = true →
    LevelNA T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoopA at hl
    cases h1 : stOKA T k t.cuts.length next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStepA hB ht hn h1
      · exact levelLoopA_ok hB ht hn ss hs' hl st hst
def cfgChkA (t : TabsA) (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) && Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) && Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfgA (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : TabsA)
    (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) : Prop :=
  baseOKA T R E = true ∧ TabsPA R T t ∧ n0 = t.cuts.length ∧ M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧ blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧ allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧ cuts = toC16 t.cuts
theorem mkDagCfgA {R T E t n0 blkM M N pow2N repM allM PM QM} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hc : cfgChkA t n0 blkM M N pow2N repM allM PM QM = true) :
    DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM (toC16 t.cuts) := by
  simp only [cfgChkA, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN,
    Nat.eq_of_beq_eq_true hpow, Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep,
    Nat.eq_of_beq_eq_true hall, hPM, hQM, rfl⟩
theorem levelStepA_fast {R T E t k next Wpart n0 nl blkM M N pow2N repM allM PM QM cuts nx}
    (hs : List Nat) (hC : DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM cuts)
    (hI : LevelNA T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts t.perms nx Wpart hs = true) :
    LevelNA T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts⟩ := hC
  subst e0 epow eblk erep eall ePM eQM ecuts hnl hnx
  exact levelLoopA_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat := match get16 cs i with | some v => v | none => 0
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
def unpack32 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let lo := Nat.mod w 18446744073709551616
    let hi := Nat.div w 18446744073709551616
    unpack16 [lo, hi] ++ unpack32 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 8 then let h := get16D pal b; rdNib pal h n bs (h :: acc)
    else if Nat.beq b 8 then let h := Nat.add prev 1; rdNib pal h n bs (h :: acc)
    else if Nat.blt b 11 then
      match bs with
      | x :: rest => let h := get16D pal (Nat.add 8 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 11 then
      match bs with
      | x :: rest => let h := Nat.add prev (Nat.add x 2); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 12 then
      match bs with
      | n0 :: n1 :: n2 :: rest2 => let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 13 then
      match bs with
      | a :: b2 :: rest2 => let h := get16D pal (Nat.add 40 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 => rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 14 then
          match rest with
          | b2 :: rest2 => let h := get16D pal (Nat.add 296 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 => let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 => let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack32 ws) []
def decOne (wt : List (List Nat)) (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, x => get16D wt (Nat.sub (Nat.mod x base) 1) :: decOne wt base f (Nat.div x base)
def decSt (wt : List (List Nat)) (base : Nat) (xs : List Nat) : List (List Nat) :=
  xs.map (decOne wt base 12)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p; unfold PEqualNP.MetaComplexity.tableIndex; rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := fun k => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]; omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r); rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := fun r => by rw [bit_W]; simp only [fOf, sample_ti]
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
  set a0 := bif b0 then 1 else 0; set a1 := bif b1 then 1 else 0; set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0; set a4 := bif b4 then 1 else 0; set a5 := bif b5 then 1 else 0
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
theorem sample_surj (x : Fin 6 → Bool) : sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x; rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem tooSmall_aon {T V : Nat} {E} (hB : baseOKA T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowNA [0, 1, 2, 3, 4, 5] T V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have b := baseOKA_ok hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  have out := get_repA (execute C.gates theInputs) C.output
  rw [goalEq] at out
  obtain ⟨k, u, S, hk, run, sub⟩ := extractA C.gates theInputs legal b.2.2.2 (out.resolve_right (fun hn => hn b.2.2.2))
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.1 a (List.mem_toFinset.mp ha); exact raw_requiredA run theInputs a sub r s hd iso
  have steps := list_runA (eq ▸ run) theInputs b.2.1 rfl
  obtain ⟨q, bank, built, hit, _⟩ := contractionA (observe_proper b.2.2.2) steps (theInputs.map observe) ReachA.start (fun _ h => Or.inl h)
  have bound := hf q bank built hit
  omega
def W_tab : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0x5555555555555555,0xaa00aa00aa00aa00,0xffff0000ffff,0xfffff0f0fffff0f0,0x3333333333333333,0xf0f0f0f0f0f0f0f,0xaaaaa0a0aaaaa0a0,0xccccc0c0ccccc0c0,0x55ff55ff55ff55ff,0xffffccccffffcccc,0xf0f00000f0f],[0xffffaaaaffffaaaa,0x8888888888888888,0xff00aa00ff00aa00,0xaaaa0000aaaa0000,0xfff0fff0fff0fff0,0xff00ff00ff00ff,0xfafafafafafafafa,0xffffc0c0ffffc0c0,0xa0a0a0a0a0a0a0a0,0xf0f00000f0f0,0xfafaf0f0fafaf0f0,0xffff5555ffff5555,0xfa00fa00fa00fa00,0xaaaa0000aaaa,0xc8c8c8c8c8c8c8c8,0xc0c0c0c0c0c0c0c0],[0xaaaa8888aaaa8888,0xeeeeeeeeeeeeeeee,0xfaf0faf0faf0faf0,0xaa000000aa000000,0xccc0ccc0ccc0ccc0,0xffffaa00ffffaa00,0xcccc0000cccc0000,0x55555f5f55555f5f,0xf5f5f5f5f5f5f5f5,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xffff0f0fffff0f0f,0xffffa0a0ffffa0a0,0x3f3f00003f3f,0x8800880088008800,0xff55ff00ff55ff],[0xffff8888ffff8888,0xccccffffccccffff,0xf000f000f000f,0xffaaffaaffaaffaa,0xc8c8c0c0c8c8c0c0,0xfaf0f0f0faf0f0f0,0xeecceecceecceecc,0xf0f00000f0f00000,0xffc0ffc0ffc0ffc0,0xc8c0c8c0c8c0c8c0,0xdddddddddddddddd,0xa0a0a0a0a0a0a0a,0xaa00a000aa00a000,0xcccc4444cccc4444,0xaaaa8080aaaa8080,0xa000a000a000a000],[0x5ff05ff05ff05ff,0x33333f3f33333f3f,0xaaa0aaa0aaa0aaa0,0x555500005555,0xcccccfcfcccccfcf,0xfffffafafffffafa,0xe0e0e0e0e0e0e0e0,0x3333000033330000,0x333300003333,0xeecceac0eecceac0,0xaaaaafafaaaaafaf,0xcccceeeecccceeee,0xee00ee00ee00ee00,0xfcfcf0f0fcfcf0f0,0x5555505055555050,0xfffff5f5fffff5f5],[0xeeeee0e0eeeee0e0,0xfafa0000fafa,0xeac0eac0eac0eac0,0xf000f000f000f0,0x4444444444444444,0xcc00cc00cc00cc00,0xf5fff5fff5fff5ff,0xff00fa00ff00fa00,0xaa000000aa00,0x5555777755557777,0xfffffaf0fffffaf0,0x5050f0f05050f0f,0xeeeeeaeaeeeeeaea,0x5555ffff5555ffff,0x3333303033333030,0xffff55ffffff55ff],[0xa8a8a8a8a8a8a8a8,0xee00ea00ee00ea00,0xc0c0c0c0c0c0c0c,0xfafa0000fafa0000,0xf0f00000f0f0000,0xf8f8f8f8f8f8f8f8,0xffff8800ffff8800,0xff88ff88ff88ff88,0x333f333f333f333f,0xff0fff0fff0fff0f,0xe0c0e0c0e0c0e0c0,0x5555000055550000,0xff55ff55ff55ff55,0xeeccaa00eeccaa00,0x505050505050505,0x5050505050505050],[0xddffddffddffddff,0xaaaaffffaaaaffff,0xaaaafafaaaaafafa,0xeaeaeaeaeaeaeaea,0xf0f0fffff0f0ffff,0x777700007777,0xffffa000ffffa000,0xf0f0fafaf0f0fafa,0xffff0a0affff0a0a,0x3737373737373737,0xcc44cc44cc44cc44,0xaa00aa00aa00aa,0xaa00faf0aa00faf0,0xccccc8c8ccccc8c8,0xcccc8888cccc8888,0x7777777777777777],[0xfffafffafffafffa,0xfcf0fcf0fcf0fcf0,0xccccc8c0ccccc8c0,0xff00ea00ff00ea00,0xffffe0e0ffffe0e0,0x11ff11ff11ff11ff,0xaa008800aa008800,0xf3f3f0f0f3f3f0f0,0xffffeaeaffffeaea,0xaa00af00aa00af00,0xa000a000a000a00,0xfcfc0000fcfc0000,0xfffffcfcfffffcfc,0x3f003f003f003f,0xbbbbbbbbbbbbbbbb,0xddff55ffddff55ff],[0xeecce0c0eecce0c0,0xc8c0c0c0c8c0c0c0,0x3030f0f03030f0f,0xfa000000fa000000,0xcccc0000cccc,0xf5f55555f5f55555,0xf0f0a0a0f0f0a0a0,0xf000f000f000f000,0xe0e0e0e0e0e0e0e,0xffa0ffa0ffa0ffa0,0xcccfcccfcccfcccf,0xf3f3f3f3f3f3f3f3,0x3232323232323232,0xff33ff33ff33ff33,0x1133153f1133153f,0xddddd5d5ddddd5d5],[0x5f5f00005f5f,0xaaaaa8a8aaaaa8a8,0xcccc44cccccc44cc,0xea00ea00ea00ea00,0xaa00fa00aa00fa00,0xff000a00ff000a00,0xfafac8c8fafac8c8,0xeeeecccceeeecccc,0xdddd5555dddd5555,0xaa88aa88aa88aa88,0xccc8ccc8ccc8ccc8,0xddffccccddffcccc,0xcccceecccccceecc,0x8888aaaa8888aaaa,0xee00aa00ee00aa00,0xddddccccddddcccc],[0xaa00ff00aa00ff00,0xaa00ffffaa00ffff,0x55ff000055ff0000,0xeeeeaaaaeeeeaaaa,0x50f050f050f050f,0xcc88cc88cc88cc88,0xcc00cc00cc00cc,0xd5d5d5d5d5d5d5d5,0xddffd5ffddffd5ff,0xfa00aa00fa00aa00,0x11111f1f11111f1f,0xff05ff00ff05ff,0x55ff000055ff,0xaaaa0f0faaaa0f0f,0x8888808088888080,0xeeeeececeeeeecec],[0xf000a000f000a000,0xfafaaaaafafaaaaa,0xf5f50000f5f50000,0x55ffffff55ffffff,0x2222222222222222,0x303030303030303,0xeee0eee0eee0eee0,0x55005500550055,0x153f153f153f153f,0x8888bbbb8888bbbb,0xf5f50000f5f5,0xffffe0c0ffffe0c0,0x8888cccc8888cccc,0xcc008800cc008800,0xffff4444ffff4444,0xeeee0000eeee0000],[0xffffddddffffdddd,0xa0a0aaaaa0a0aaaa,0xf5f5f0f0f5f5f0f0,0xffe0ffe0ffe0ffe0,0x3330333033303330,0x1f1f00001f1f,0x50f0f0f050f0f0f,0xc0c0ffffc0c0ffff,0x5555444455554444,0xccccc4c4ccccc4c4,0xf5fff0f0f5fff0f0,0xc0c0f0f0c0c0f0f0,0x8888c8c88888c8c8,0xfff0faf0fff0faf0,0xecececececececec,0xffffc8c8ffffc8c8],[0xfaf00000faf00000,0xfcfcccccfcfccccc,0x2200220022002200,0x3030303030303030,0x88aa88aa88aa88aa,0xffc8ffc8ffc8ffc8,0x3230323032303230,0xeeeaeeeaeeeaeeea,0xcceecceecceeccee,0xaa000f00aa000f00,0xccc0c8c0ccc0c8c0,0x37373f3f37373f3f,0xd5ffd5ffd5ffd5ff,0x50f050f050f050f0,0x55ff50f055ff50f0,0x3333111133331111],[0xa0a0f0f0a0a0f0f,0xff000f00ff000f00,0xeecccccceecccccc,0xeecc0000eecc0000,0xafaf0f0fafaf0f0f,0xa800a800a800a800,0xffff5050ffff5050,0x7777555577775555,0x5f5f55555f5f5555,0x8880888088808880,0xfff5fff5fff5fff5,0xff44ff44ff44ff44,0xcdcdcdcdcdcdcdcd,0xf000f000f000f00,0xffc0eac0ffc0eac0,0xffcceac0ffcceac0],[0xfefef0f0fefef0f0,0xee00e000ee00e000,0xe0c0e0c0e0c0e0c,0x55557f7f55557f7f,0x5555575755555757,0x113355ff113355ff,0xfffff5fffffff5ff,0xaaaa00aaaaaa00aa,0x8800cccc8800cccc,0xa0a0f0f0a0a0f0f0,0xfafaa0a0fafaa0a0,0x11ff55ff11ff55ff,0x5ff55ff05ff55ff,0xcccceaeacccceaea,0xc800c800c800c800,0xfffffa00fffffa00],[0xffff0505ffff0505,0xf8f0f8f0f8f0f8f0,0xeaeac0c0eaeac0c0,0xfaf0aa00faf0aa00,0x44cc44cc44cc44cc,0xf0f0a0a0f0f0a0a,0xffffd5d5ffffd5d5,0x3333bbbb3333bbbb,0xf0f05050f0f05050,0x5555f5f55555f5f5,0xa0a00000a0a0,0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xa8a0a8a0a8a0a8a0,0x30f030f030f030f,0x555f555f555f555f],[0x5550555055505550,0xf5f0f5f0f5f0f5f0,0xfaaafaaafaaafaaa,0xeeaaeeaaeeaaeeaa,0xfffcfffcfffcfffc,0xf4f4f4f4f4f4f4f4,0x5500550055005500,0x11ff15ff11ff15ff,0xfefcf0f0fefcf0f0,0xfaf00000faf0,0xfdfd0000fdfd0000,0xf0f00f0ff0f00f0f,0x55ff5fff55ff5fff,0xaa00af0faa00af0f,0xffffcfcfffffcfcf,0xa000f0f0a000f0f0],[0x5050f0f05050f0f0,0xc0c0f0f0c0c0f0f,0x8800c8c08800c8c0,0xaaaa5555aaaa5555,0xff00a000ff00a000,0x15ff15ff15ff15ff,0xaf00aa00af00aa00,0x505ffff0505ffff,0xeccceccceccceccc,0xffffa8a8ffffa8a8,0xfdfdfdfdfdfdfdfd,0x2a2a00002a2a,0xafafaaaaafafaaaa,0x5f5f5f5f5f5f5f5f,0x7744774477447744,0x77007700770077],[0xffeaffeaffeaffea,0x373f373f373f373f,0xccc4ccc4ccc4ccc4,0x888a888a888a888a,0xddccddccddccddcc,0x33bb33bb33bb33bb,0x88c888c888c888c8,0xee00ee00ee00ee,0xaa80aa80aa80aa80,0xdd55dd55dd55dd55,0xf555f555f555f555,0xaaafaaafaaafaaaf,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2,0xaa22aa22aa22aa22,0xff0aff0aff0aff0a],[0xff0cff0cff0cff0c,0xaafaaafaaafaaafa,0x8800bb338800bb33,0xaa000a00aa000a00,0xfeccfa00feccfa00,0x77ff000077ff,0xff555555ff555555,0xaaa0a0a0aaa0a0a0,0xeac8eac0eac8eac0,0xffffeac0ffffeac0,0xaaaabfbfaaaabfbf,0xeaeae0e0eaeae0e0,0xffff8080ffff8080,0xffff44ccffff44cc,0xa000f0f0a000f0f,0xf1f3f1f3f1f3f1f3],[0xcdcfcdcfcdcfcdcf,0x55fff5ff55fff5ff,0x55ff050f55ff050f,0x5555aaaa5555aaaa,0xddddd0d0ddddd0d0,0x1111151511111515,0xbbbb0000bbbb,0xaaaa0a0aaaaa0a0a,0xfff5ff00fff5ff,0x55ff05ff55ff05ff,0xfeccfeccfeccfecc,0xffff05ffffff05ff,0xfa000000fa00,0xaa008000aa008000,0xaa00a800aa00a800,0xfafaf8f8fafaf8f8],[0xf5ff55fff5ff55ff,0x1133113311331133,0xffff0a00ffff0a00,0x8800aa008800aa00,0xa000aa00a000aa00,0xfcfca8a8fcfca8a8,0xfcfcf8f8fcfcf8f8,0xffcceeccffcceecc,0xf000a000f000a00,0xf0fff5fff0fff5ff,0xeaea0000eaea,0xc0c0eaeac0c0eaea,0xfdfd5555fdfd5555,0xf5f5c4c4f5f5c4c4,0xdddd0000dddd0000,0xf1f1f1f1f1f1f1f1],[0x1111111111111111,0x888800008888,0xf0c0f0c0f0c0f0c0,0xfc00fc00fc00fc00,0x33ff33ff33ff33ff,0x6666666666666666,0xeae0eae0eae0eae0,0x1f001f001f001f,0x111f111f111f111f,0xff0eff0eff0eff0e,0xee0eee0eee0eee0e,0xece0ece0ece0ece0,0xccffccffccffccff,0x3337333733373337,0xff80ff80ff80ff80,0x3300330033003300],[0xcc40cc40cc40cc40,0xa0f0a0f0a0f0a0f,0x7733773377337733,0xf888f888f888f888,0x88008800880088,0x5f005f005f005f,0xeca0eca0eca0eca0,0xfac8fac8fac8fac8,0xff05ff05ff05ff05,0xfca8fca8fca8fca8,0xffa8ffa8ffa8ffa8,0x5757575757575757,0x5577557755775577,0xaaa8aaa8aaa8aaa8,0xfff3fff3fff3fff3,0xff50ff50ff50ff50],[0xaeaeaeaeaeaeaeae,0xafaaafaaafaaafaa,0xf0faf0faf0faf0fa,0xaaeeaaeeaaeeaaee,0xf0fcf0fcf0fcf0fc,0xccfcccfcccfcccfc,0xf0a0f0a0f0a0f0a0,0x55555a5055555a50,0x5a5a00005a5a,0xc8c8eaeac8c8eaea,0xcdff05ffcdff05ff,0x50505a5a50505a5a,0xc800ccccc800cccc,0xaaaaa080aaaaa080,0x1f3f00001f3f,0x11331f3f11331f3f],[0x373f3f3f373f3f3f,0x55ffaa0055ffaa00,0xaa0055ffaa0055ff,0x55ffaaaa55ffaaaa,0xaa000f0faa000f0f,0x5555aa005555aa00,0xeac0e0c0eac0e0c0,0xfdff0000fdff0000,0xccccc4ccccccc4cc,0xfdfff0f0fdfff0f0,0x88aa888888aa8888,0x2200333322003333,0xa0aaa0a0a0aaa0a0,0x3333113333331133,0x50f0f0f050f0f0f0,0xaf000f00af000f00],[0x8888444488884444,0xc0ffd5ffc0ffd5ff,0xccff55ffccff55ff,0xf0c0e0c0f0c0e0c,0xff00faf0ff00faf0,0xff15ff00ff15ff,0xaa00bf00aa00bf00,0x55555a5a55555a5a,0xccccfafaccccfafa,0xddddc0c0ddddc0c0,0x55550f0f55550f0f,0x55ff50ff55ff50ff,0xfff0ff00fff0ff,0x45ff45ff45ff45ff,0x44ff55ff44ff55ff,0x50ff55ff50ff55ff],[0x5050fafa5050fafa,0xfa00c800fa00c800,0x505373705053737,0xffffc800ffffc800,0xfecc0000fecc0000,0x5ffffff05ffffff,0xcdffcdffcdffcdff,0xfa00fffffa00ffff,0xc8c8fafac8c8fafa,0x5fff00005fff,0xfaf0c8c0faf0c8c0,0xffff050fffff050f,0xeac0c0c0eac0c0c0,0xaf0f0f0faf0f0f0f,0xeac00000eac00000,0xffffa800ffffa800],[0xfdfffdfffdfffdff,0x55ff77ff55ff77ff,0xffffddffffffddff,0xf4fcf4fcf4fcf4fc,0xddff0000ddff0000,0xdcfcdcfcdcfcdcfc,0xffff50f0ffff50f0,0xa0aaa0aaa0aaa0aa,0xf5ff0000f5ff0000,0xba30ba30ba30ba30,0xbb33aa00bb33aa00,0xaf0faa00af0faa00,0xf0f0faf0f0f0faf0,0x15153f3f15153f3f,0xeeeec0c0eeeec0c0,0xfc00a800fc00a800],[0xff008800ff008800,0xf0f05555f0f05555,0xfcf0f8f0fcf0f8f0,0xf0c0e0c0f0c0e0c0,0xccffddffccffddff,0xea000000ea000000,0x575700005757,0xeeeea0a0eeeea0a0,0xfdfdf0f0fdfdf0f0,0xcccc4040cccc4040,0xafaf0000afaf,0x2222333322223333,0x7575757575757575,0xf0f0f5f5f0f0f5f5,0xba00ba00ba00ba00,0xbb00aa00bb00aa00],[0x5555050555550505,0xfffff8f8fffff8f8,0xfe00fe00fe00fe00,0xff00ee00ff00ee00,0xfefcfefcfefcfefc,0xffffeeccffffeecc,0xcccc8800cccc8800,0xf0f0a000f0f0a000,0xdcdcdcdcdcdcdcdc,0xbabababababababa,0xbbbbaaaabbbbaaaa,0xfefefefefefefefe,0xffffeeeeffffeeee,0xffffffff00000000]]

def s0_T : Nat := 11212726789901884315
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[]],[0,1,3,4,7],[2,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,8,16,128]
def s0_QM : List Nat := [4,32,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_2 : List (List Nat) := decSt W_tab 527 [0x47f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelNA s0_T 2 s0_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
def s0_d_3 : List (List Nat) := decSt W_tab 527 [0x87bea,0xb20109,0x153489,0x15327e,0x87bdc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 1) (nx := s0_x_2) (decHints s0_P 1 [0]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 5 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 527 [0x153484]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 5) (nx := s0_x_3) (decHints s0_P 5 [0x88880]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 1953184666628070171
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,8,16]
def s1_QM : List Nat := [4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_3 : List (List Nat) := decSt W_tab 527 [0x157664,0x87bea,0x153489,0x15327e,0x87bdc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 5 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 527 [0x153484]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 5) (nx := s1_x_3) (decHints s1_P 5 [0x88880]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 3399988123389603631
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,4,8,32]
def s2_QM : List Nat := [16,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 527 [0x153484]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 795741901218843403
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [1,2,8]
def s3_QM : List Nat := [4,16,32,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := decSt W_tab 527 [0x153484]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 783356813262129887
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (3689348814741910323,5,[0,3,2]) := mkSliceA (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SlicePropA s4_R s4_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SlicePropA s4_R s4_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SlicePropA s4_R s4_T (17361641481138401520,4,[1,0,3]) := mkSliceA (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(3689348814741910323,5,[0,3,2]),(12297829382473034410,4,[1,3,2]),(14757395258967641292,4,[0,2,3]),(17361641481138401520,4,[1,0,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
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
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(1,[]),(2,[]),(0,[(2,0,0)]),(3,[]),(0,[(2,2,0)]),(0,[(2,1,0)])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[0,1,2,3,4,6,7,9,11],[5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [1,2,4,8,16,64,128,512,2048]
def s4_QM : List Nat := [32,256,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 8 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,8,9,5,7,1,11,3,14,15,16,10,12,13,4],[17,18,6,19]]
def s4_d_3 : List (List Nat) := decSt W_tab 527 [0x125193,0x117971f7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 2 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 527 [0x22edd500,0x17731ee91,0x22edc9cb,0x117716cc,0x22fa7fda,0x22fd99cf,0x17731f6ba,0x17731ee83,0x177362b6f,0x22edd2e3,0x2ba7261d,0x1176f9fa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 4 [0x2382]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 12 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 527 [0x4801b012d9,0x22edc8a6,0x4801b012c7,0x17731f6b5,0x48042bc0a6,0x22fa8145,0x22edc898,0x4801b012d6,0x2ba71bd2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 12) (nx := s4_x_4) (decHints s4_P 47 [0xb08b0b11810988881b82097618828680,0xab59905755eb0bba9fb07b8448bb2]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 9 = s4_d_5.length := by decide +kernel
def s4_d_6 : List (List Nat) := decSt W_tab 527 [0x22fa8140]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelNA s4_T 6 s4_d_6 := levelStepA_fast (nl := 9) (nx := s4_x_5) (decHints s4_P 21 [0x887b4009b14872e016b182000]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 7 := lowSearchA s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 12225489209634957737
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[],[1]],[0,3,5,7],[1,2,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [1,8,32,128]
def s5_QM : List Nat := [2,4,16,64]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,4,2,7,3]]
def s5_d_2 : List (List Nat) := decSt W_tab 527 [0x567c,0x2d5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelNA s5_T 2 s5_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 2 = s5_d_2.length := by decide +kernel
def s5_d_3 : List (List Nat) := decSt W_tab 527 [0xb20109,0x5677,0x153489,0x87bdc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 3 [0x80]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 4 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 527 [0x153484]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 6 [0x548120]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 10055284024492657547
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [1,2,8,128]
def s6_QM : List Nat := [4,16,32,64]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := decSt W_tab 527 [0x153484]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 4 := lowSearchA s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 9996736335970011835
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceDA := [(3689348814741910323,4,[0,2,3]),(17361641481138401520,4,[0,1,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[0,1,3,4,5,7,9,11,15],[2,6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1,2,8,16,32,128,512,2048,32768]
def s7_QM : List Nat := [4,64,256,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 2 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,4,1,5]]
def s7_d_4 : List (List Nat) := decSt W_tab 527 [0x22edc8a6,0x25697673,0x22fa8145,0x2ba71bd2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 4 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 527 [0x22fa8140]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 8 [0x58082001]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 6 := lowSearchA s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 9476562641788044163
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[],[1]],[0,1,7],[2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [1,2,128]
def s8_QM : List Nat := [4,8,16,32,64]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,1,5,2]]
def s8_d_3 : List (List Nat) := decSt W_tab 527 [0x153495,0x153489,0x87bdc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 527 [0x153484]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 3) (nx := s8_x_3) (decHints s8_P 5 [0x43210]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9497955066440549327
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SlicePropA s9_R s9_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceDA := [(6148914691236517205,5,[1,2,3]),(12297829382473034410,5,[1,2,3]),(18374966859414961920,5,[0,1,2])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(0,0,2)]),(1,[]),(2,[]),(0,[(2,0,0)]),(1,[(2,0,0)]),(2,[(2,1,0)]),(0,[(2,1,0)]),(1,[(2,1,0)]),(2,[(2,2,0)])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[0,1,2,3,6,7,8,9,15],[4,5,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [1,2,4,8,64,128,256,512,32768]
def s9_QM : List Nat := [16,32,1024,2048,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 11 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,4,2,5,8,11,14,15,16,12,13,3,7,1,6,9],[10,17]]
def s9_d_4 : List (List Nat) := decSt W_tab 527 [0x2d0b5562,0xd38f747c0,0x2ba71d41,0x2d0b159a,0x12df1c0e,0x22e99e3e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 6 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 527 [0x4801b05292,0x494485d13e,0x2ba7cab8,0x4801b012ca,0x22fa7f3a,0x4801b012cb,0x22edc898]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 6) (nx := s9_x_4) (decHints s9_P 35 [0x499b303386968839889b25222ab05950,0x896b407448439]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 7 = s9_d_5.length := by decide +kernel
def s9_d_6 : List (List Nat) := decSt W_tab 527 [0x22fa8140]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelNA s9_T 6 s9_d_6 := levelStepA_fast (nl := 7) (nx := s9_x_5) (decHints s9_P 17 [0x118886001117b1856e0]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 7 := lowSearchA s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 12442509728149187756
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceDA := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128]
def s10_QM : List Nat := [1,2,16,64]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := decSt W_tab 527 [0x153484]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelNA s10_T 3 s10_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 4 := lowSearchA s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9850930073206884533
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SlicePropA s11_R s11_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SlicePropA s11_R s11_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SlicePropA s11_R s11_T (3689348814741910323,4,[2,0,3]) := mkSliceA (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SlicePropA s11_R s11_T (1085102592571150095,5,[1,0,3]) := mkSliceA (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SlicePropA s11_R s11_T (71777214294589695,5,[2,0,1]) := mkSliceA (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceDA := [(14757395258967641292,5,[0,2,3]),(12297829382473034410,4,[1,2,3]),(17361641481138401520,4,[0,1,3]),(3689348814741910323,4,[2,0,3]),(1085102592571150095,5,[1,0,3]),(71777214294589695,5,[2,0,1])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(0,[(1,1,2),(2,3,0)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(5,[(1,1,2),(0,3,0)]),(4,[(0,1,0)]),(0,[]),(4,[(0,0,2)]),(0,[(2,0,0)]),(4,[(2,1,0)]),(0,[(2,2,0)]),(4,[(2,2,0)]),(5,[(1,1,2)]),(0,[(2,1,0)]),(5,[(2,1,0)]),(5,[(2,2,0)]),(5,[(0,2,0)]),(5,[(2,0,0)]),(4,[(2,0,0)]),(0,[(1,1,2),(2,0,0)])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[]],[0,2,4,5,7,11,15],[1,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [1,4,16,32,128,2048,32768]
def s11_QM : List Nat := [2,8,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 23 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[5,6,9,3,4,2,0,17,12,14,11,20,13,21,18,16],[10,19,8,15,1,23,38,105,108,7,43,57,35,37,46,66],[100,135,24,25,27,32,36,40,41,42,44,45,47,49,51,56],[68,74,81,82,83,90,101,102,106,109,22,120,122,123,176,184],[187,203,26,28,29,30,31,33,48,53,60,61,65,67,69,71],[72,73,77,78,85,88,91,92,94,96,107,110,111,126,130,133],[136,137,142,143,145,147,148,149,153,161,162,177,178,183,188,189],[191,199,205,207,209,219,34,50,54,55,58,63,70,79,80,84],[86,87,93,97,98,99,103,112,113,116,119,121,127,128,129,131],[138,140,144,151,152,154,157,163,166,167,168,173,180,185,190,196],[201,202,204,210,39,52,59,62,64,75,76,89,95,104,114,118],[124,125,132,134,139,141,146,155,156,158,159,160,164,165,169,171],[174,175,179,182,186,192,194,195,197,200,211,212,213,215,216,222],[223,229,262,263,115,117,150,170,172,181,193,206,208,218,221,228],[230,253,511,198,214,217,220,224,225,227,231,232,233,234,235,236],[239,240,243,244,245,247,248,251,254,261,276,278,279,280,281,288],[289,290,297,298,299,300,301,319,320,321,329,330,333,338,339,342],[343,346,350,375,376,377,378,382,383,385,386,424,425,433,434,435],[440,446,450,469,471,472,473,476,477,514,515,519,520,521,522,524],[529,530,543,546,559,563,564,580,226,237,238,241,242,246,249,250],[252,255,256,257,258,260,264,265,266,270,271,272,273,277,282,284],[286,287,292,294,295,296,303,305,306,308,309,311,312,313,314,318],[322,324,325,326,327,328,331,332,334,335,336,337,340,341,344,345],[347,351,354,355,356,357,359,360,361,363,365,368,369,371,372,373],[374,379,380,384,387,388,389,390,392,393,394,395,398,399,400,403],[405,406,407,412,413,416,417,419,420,421,422,426,427,428,429,432],[436,437,438,439,441,442,443,447,448,449,459,460,461,462,463,467],[468,470,474,475,478,479,480,483,484,485,486,487,488,489,491,492],[494,495,496,500,501,505,506,507,508,509,510,512,513,517,518,523],[526,527,528,531,532,534,535,536,537,538,540,542,544,545,547,548],[549,550,551,553,554,556,557,558,560,561,562,565,566,567,568,569],[571,573,575,578,582,583,585,586,259,267,268,269,274,275,283,285],[291,293,302,304,307,310,315,316]]
def s11_d_3 : List (List Nat) := decSt W_tab 527 [0xf1e292,0x5901c3,0x17085e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelNA s11_T 3 s11_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 3 = s11_d_3.length := by decide +kernel
def s11_d_4 : List (List Nat) := decSt W_tab 527 [0x2c22014f,0x38bde21fa,0xb8ecda6f,0xb8ec9267,0xb8ec905c,0xb73c4fec,0x38b52471c,0x73989d891,0x241231b2,0x26b6a740e,0x2630a1c4,0x22fa80b6,0xb7ea3c11,0x1f21fed88,0xb7ea77c4,0xb8256315,0xaf152e665,0x1f158daf0,0x2ba30268,0x23934eb7,0xb7ea0faf,0x465bc41bb,0xb7ea0f35,0xb7ea31ba,0x177255b07,0x22fa806f,0x295e4c82,0x739815ec4,0x2412e033,0x7398a229c,0x73989da94,0x739815ed3,0x22edca15,0x26b6e983b,0x2630ebcf,0x2630a3c7,0x22edca16,0x6c8182570,0x22edd371,0xd6d4afdf9,0x11781e4c,0x296f4006,0x53f8d3d9c,0x53f8d49f6,0x22e9bd8e,0x10e75831f,0x23db19de,0x2973c4f4,0x23824cbe,0x22e9bd7d,0x142cd7639,0xbb028920,0xb7ea4c78,0xbb02c4d3,0x2368ae4d,0xb7450636,0xb744c8e8,0xb7b7343f,0x22fa89f5,0x2368b860,0x2c220b9a,0x22ea84ce,0x2ba3d808,0x10e75664d,0x10e757d30,0xb73c4fc8,0x2e734c5b,0x1f1d7dc59,0x22faf48d,0x23db1a08,0x1f1d84fa1,0x237a16eb,0x2379a2d0,0x2379abe3,0x22edd38d,0x2379a275,0x22e99ee8,0x22fb7a5c,0xb7eb8351,0xb8ec9262,0x1c5b6257e,0x24d0e711,0xb825ad20,0x22fac952,0x1f14c018b,0xb8256518,0xb73c4f3a,0x1f14c017b,0x1f159020d,0x2c3b6f0d,0x1f1f1499f,0x1f1592f57,0x1f1f149a4,0x1f158c240,0x2ba72695,0x2ba2f1f0,0x32310b75,0xb73c4fc9,0x23821c6e,0x250c832f,0x250c4362,0x22edd3f7,0x22e99f52,0xb7eb6cac,0xb7ea58d7,0xb7ea0f1e,0x177bdc7ac,0x177297f34,0x23821b93,0xb7451290,0xb744c8d7,0x239358f6,0x22fa89e4,0x238225a6,0x2c3b78e0,0x22ea61cf,0x2ba3b509,0x142cd5967,0x22fd1614,0x25b9f959,0x26bc7d05,0x26bcc512,0x1f1e0544e,0x23821c70,0x2382a334,0x22ea13f3,0x142cdccaf,0xbb03e507,0xb746266a,0xb744c9fc,0xba087f4b,0xbdcf01b6,0xb82563fd,0xb825ad25,0xb825636c,0xb7d0a1fd,0x1f1e0543e,0x88dc5ceca,0xb744d322,0xb7d0abd0,0x238225ce,0xb738e973,0x22ea6299,0xb738e7f9,0x22ea61f7,0x142cd7029,0xbb5fc476,0xb745c395,0xbb5fc47b,0xb745c39a,0x88dc587d8,0xb7475f52,0xb744d38e,0xb74d54cd,0x22fececb,0x118c4121,0xb746057a,0x25763584,0x39cc4f7c5,0xb739c64d,0x22eb404b,0x8e3e176,0x39cc0c320,0xb9c4b13b,0x54839c7d3,0x22f061ad,0x39ccea410,0x2578c426,0x24ee8ef1,0x2da7e22b,0x2f7a1524,0x22fdb6a6,0x2846a2c6,0x27b25002,0x22edd46a,0x22fdbac4,0x22fa8ac1,0x24ee993c,0x2da7ec76,0x39ccd715e,0x34826a9f,0x22feceec,0x34828182,0x2715837e,0x39cc4f7a8,0x22edd30b,0x39cc0c303,0x22e99e66,0x2ba57bfc,0x54839b111,0x7f0b10963,0x2ba57e0b,0xe234434]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 3) (nx := s11_x_3) (decHints s11_P 13 [0xc98660bd9666aa8d9d9]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 193 = s11_d_4.length := by decide +kernel
def s11_d_5_0 : List (List Nat) := decSt W_tab 527 [0x489ec4a4d2,0x4b4fe897a8,0x22fabcf3,0x4b4ff55047,0x4b4ff54e3c,0x727fd8bb6b8,0x3a6016f0c85,0x17caf0157d0,0x74be890322b,0x17caf0e1071,0x17caf09d390,0xb8ec9262,0x74bdfe397ad,0x74bdfe395a2,0x74bdfd6df00,0x74be890323a,0x4801b01400,0x24123144,0x17947247594,0x480237af60,0x48feaa653c,0x5af42ca308,0x489ec4e085,0x30460272ebb,0x17946f5d9f8,0x90cd99b9f92,0x489ec4a540,0x489ec4c5ba,0x489eb80f18,0x4801b0362e,0x19d3a5acb28,0x490767d254,0x3a6016f4a47,0x306029642d8,0x17ae964ee15,0x3a6016f0cf3,0x3a6016f2d6d,0x3a6016276cb,0x3a60a1bca05,0x4801b03687,0x3ffccfa3f3b,0x1f158b7fd,0x179471bfbd2,0x48022f5823,0x5ae2b9fcaa,0x17a9ae53c40,0x17a9ae0ff5f,0xb7ea0ec7,0x3045fdadf1b,0x3045fdb01a0,0x3045fca0e21,0x3046883615b,0x559a9571b4,0x51c0c7ba06,0x179469cda5c,0x90d6de5e8d0,0x17947312c37,0x179469cd9e2,0x179469cfc67,0x1794698bf8a,0x17935261938,0x47e77fff84,0x4801b11837,0x47e780e1ce,0x59dd031f9a,0x493bcc7e20,0x7a5ab6ecc7e,0x4801f3eb25,0x47e7c7f199,0x59dd4a2f65,0x47df0ea6a6,0x59d490e472,0x4801b035fb,0x47e7c7fc15,0x76fcadb5a89,0x23f40a2d3e,0x4801b0363b,0x47e77fffa5,0x59dd0246e3,0x59dd4a50bb,0x59d490fdc7,0x23f40a4421,0x4907ef7072,0x4a417784e5,0x2412e02e,0x4802385de1,0x49001278f2,0x73989da8f,0x24123347,0x4a417784f4,0x26b6e8df0,0x480237f8fd,0x4804f2edf5,0x1794724bf9f,0x17949dfb497,0x2630a3c2,0x17947247797,0x17a4c5498fa,0x48feae7f46,0x48feae8969,0x5af430c735,0x22edc926,0x76fcb62f8a7,0x262acc32d9c,0x4801b01408,0x48feae7f67,0x59dd024696,0x262acc3447f,0xacdd39fef2c,0xacddc0041dd,0x4801b01303,0x3097c719e35,0x17e633c12be,0xacdd353a75f,0xacdd353a554,0xacddc0041ec,0x4801b01456,0x47e7fefec9,0x2368ae23,0x489eb3e09f,0x19d202aa323,0x490767d25b,0x3a60a1bb363,0x48086464c5,0x4c442db0cc,0x17a9ad885a4,0x47e8186c0f,0x17947312c3e,0x23821b69,0x179469d0ad0,0x1794698cdf3,0x179352627a1,0x47e7800ded,0x493bcc7e14,0x480211954c,0x59dd67d98c,0x4d27002392,0x4d26fc180a,0x59d4ae8e99,0x48022af844,0x1022b5fdfca6,0x3045fdb1c5e,0x179469d1725,0x4801b05088,0x47e7fefebb,0x59dd813c87,0x48d31cd38e,0x489ec4a32b,0x19d3ad58da6,0x1022b5fe3859,0xb7450631,0x22fabcf8,0x22fa7faa,0x2368ae15,0x48022af853,0x2c22014f,0x489ec4a56a,0x17a9b318610,0x55bd7abe70,0x489eb7ec51,0x17946f5d9ec,0x17946f5d7e1,0x179ec5e05f5,0x22fbdd27,0x90cd99b9d7b,0x90ce2483a13,0x489ec4ad06,0x489eb7f664,0x19d3a5ab274,0x489ec5c70d,0x489ec4a34e,0x489eb3c1bf,0x4801abe8d5,0x19d3a567dcf,0x19d202a8651,0x1cb1600f2a99,0x59dd02fc9b,0x4801b013dc,0x19d202a9d34,0x59dd02466a,0x4907681214,0x22faf488,0x4907748afa,0x49077488ef,0x490767d285,0x490768479a,0x237a16e6,0x490767d248,0x2379a3a3,0x490767d24c,0x2379a198,0x22edc942,0x3a60a177673,0x3a5efeb7ce7,0x4803075801,0x3ffd5a6dbbc,0x7a5ab6ecc6d,0x7a5ab6ecc72,0x4801c54d7a,0x47e79953ee,0x47dee008fb,0x4016fb9da09,0x3a6016f0cd4,0x55ceed64ce,0x3a6016f0d1d,0x3045fdc5337,0x17a9bac6b8d,0x74bdfe397a8,0x179469e4dfe,0x4801b18761,0x47ea7ee772,0x59e001253e,0x3a6016f0cb6,0x3a6016f5481,0x17ae964ee46,0x17ae9653611,0x17ae964ee09,0x17ae964ebfe,0x179469cda2a,0x3a6016253f4,0x3a6016f14b9,0x3a601625e17,0x3a60a1bb151,0x3a601702ec0,0x3a6015e2972,0x3a60a177cac,0x4801abe92e,0x3a97b41f44d,0x3a5efeb852e,0x47e77ff1b0,0x3a60a1ba76c,0x59dd024616,0x480393ddee,0x179487ff7a4,0x4803932efc,0x5dbf8d61f8,0x4801b01409,0x3ffccfa8946,0x22fac94d,0x17b15038def]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_0 : LevelNA s11_T 5 s11_d_5_0 := levelStepA_fast (nl := 193) (nx := s11_x_4) (decHints s11_P 357 [0xa88a1d888a1d0ba884aa6d95d9345855,0xea5a8abdb224a1b8e1d88da4b58d1d51,0xbd9fa52be9300da9fa4e9c7da92b440b,0xbba382a0830d840d685be920d64b5a4a,0x50d1120a9210d40dc1d1ca6aa1d30d1b,0xd61af4dd1d60d1a1b1a60d0e1a850d1a,0xa84905d0b0270d80b20b60d5805d68d7,0xd625d061a3af1d3a33a1248984970d2d,0x835d7932d2794b70d32d322db925d8e7,0x2d5a942d80677a01142d19198b00235d,0x30b72d8872d89897a45d0602b1880d85,0xd5b2d5388b2d328d828d23890d890d5,0xb65da90b0bb0d53b381ba0d5ab52d88a,0x165dd2d69678a2d518d4a80bc0d580d5,0xd08b385d7b45b28b0d2938d238d34585,0xd0df2d2e2deb34e2d34462dd0d195dd2,0x91b13d16c5d7813d1703deb3803d380b,0x84db7b0913d8a4d0d014390bb5d8036,0x358d29b27ae5de5d89e0d0e8e0d5ae0d,0x3eb3401d3445b3f90119cb250d]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 : List (List Nat) := decSt W_tab 527 [0xb8256513,0x3ffccfa413e,0x3ffccfa3f33,0x3ffd5a6dbcb,0x4801b0134e,0x3ffd5a6dcfe,0x1686c9a828fc,0x1f1590208,0x3ffd5a6dbbb,0x1f158ba00,0x1f158b7f5,0x3ffd5a6dc43,0x2ba71c4a,0x4803144c6b,0x47e8033bd4,0x17947316bf7,0x179469d1939,0x179471bfbca,0x17935a95578,0x47e8033bc4,0x4804b35cc6,0x493bc0052e,0x4804b35ccb,0x4802a1e0b0,0x493bc00533,0x48022f3f73,0x59dd8583b3,0x5ae2b9ec32,0x1cd54b13a61b,0x179469cd9c3,0x4801b0145c,0x4801b0d866,0x47e780a1fd,0x59dd02dfc9,0x17947465e9f,0x17a921f3272,0x49447922e1,0x2f2730547c7,0x2f258d51ba4,0x4801b013dd,0x2f258d53287,0x59dd02466b,0x48067d09ac,0x51c974547c,0x4801b013de,0x4c443a696b,0x4c443a6760,0x4c442db1d1,0x250c832a,0x4c442db0b9,0x250c3b22,0x250c3917,0x22edc9ac,0x48071e1518,0x48071e151d,0x4803141734,0x48031416e9,0x47e8e81d5d,0x4ac44f3a50,0x179469cda0c,0x4801b0145d,0x4801b16ead,0x47e7813844,0x59dd037610,0x3045fdb28b8,0x17a9ae5864b,0x17a9ae53e43,0x17a9ad88596,0x30468877b5a,0x17a9ae1496a,0x17a9ae10162,0x3045fce282b,0x17a9ad885ce,0x90d6e8b2f06,0xb7ea58d2,0x17a9ad88591,0xb7ea10ca,0x17a9ad885be,0x1772974e9,0x3045fce324e,0x30468878588,0x3044e575a4d,0x307d9adc884,0x3044e575965,0x51c0c7b7ef,0x531dbcb94d,0x531dbcb952,0x48042bc8eb,0x48024465c6,0x179469cd9a5,0x4801b013e0,0x4801b09aa4,0x4801ac5dc7,0x47e780643b,0x59dd02a207,0x179469d237f,0x4801b05ce2,0x47e8186c01,0x59dd9aa9cd,0x17b150812dd,0x17946a9da27,0x17946a9906e,0x1794fea7f6a,0x48057f0f03,0xb745128b,0x4802446589,0x22fac952,0x22fa7f99,0x23821b5b,0x2c3b6e95,0x179469ce41d,0x179474221be,0x119bd9ad0d80,0x17946a99a5a,0x179469ce3b8,0x1794f5636f2,0x4801b01d3e,0x179492978c6,0x17946a990da,0x1794698af13,0x1794f52024d,0x4801abe899,0x17935260acf,0x59dd024581,0x90cd98ee711,0x47e8186c39,0x17947312c68,0x23821b93,0x179469cda82,0x179469d6146,0x17946992469,0x17935267e17,0x47e7806463,0x179469e3759,0xb7462665,0x90d6de5e8c4,0x90d6de5e6b9,0x90d6ddd6d03,0x1794a6b8d98,0x17b14fb5c3a,0x179469d2384,0x179469cd9cb,0x17947312c2f,0x17935be85dd,0x47e8186c29,0x17947312d1f,0x1794a6bd5a5,0x17b1503d5fc,0xb825ad20,0x17947312c2b,0xb7451290,0x17947312c8e,0xb744c8d7,0xb7d0a185,0x23821b83,0x179469cdb00,0x148eb5557868,0x148eb54cfca7,0x179469cd9b7,0x17cdaa8737b,0x179469cda83,0x1794698a6d6,0x17935260084,0x47e77fe6d0,0x179469ce402,0x179478e6990,0x17cdaa87380,0x179469ce4ce,0x119c6df756be,0x179469cd968,0x179469ce3b7,0xb744d2c3,0xb73c590d,0x179469ce3e0,0x22edd30b,0x179469dfdb5,0x17e86215f7a,0x179352608c0,0x47e77fef0c,0x17948f26159,0x17e86215d74,0xb744c943,0x1d1db566e457,0xb7382468,0x1794698af3b,0x22e99e66,0x17935262191,0x117710bc,0x179469f82c8,0xb7460575,0x47ecfa9370,0x4d1e46d07d,0x25762b39,0x76fcadb5aaa,0x39cc4ed7a,0x11adcf2f4b3c,0x47e7808949,0x59dd02c715,0x4801b035c5,0x493bcc7c09,0x2e07d82ffbb,0x4803b0d91f,0x7a5ab6fc584,0x22fb7a57,0x7a5ab6eca67,0x7a5ab6213c5,0x7a5b41b66ff,0x480405a502,0x47dedbcc1a,0x59d45e09e6,0x4801b01d47,0x47e7952189,0x76fcadb5a7d,0x23f3d752b2,0x4801b01d87,0x47e77fe6f1,0x59dd17762f,0x23f3d76995,0x51daf3b387,0x11adcf2f4b41,0x493bcc7e63,0x7a5ab6eccc1,0x4801c1b33a,0x47e795b9ae,0x59dd17f77a,0x49d8c7a900,0x5bce49e6cc,0x1d2f169edae5,0x4801c1eacf,0x59dd182f0f,0x4801b2be3a,0x493bcc8654,0x493bbfcfb2,0x2e07d830a06,0x22fd1a32,0x51b80e66cb,0x27b247c2,0x4801c36388,0x47e79769fc,0x4801b10dec]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_1 : LevelNA s11_T 5 s11_d_5_1 := levelStepA_fast (nl := 193) (nx := s11_x_4) (decHints s11_P 470 [0xd1cb01e670b01d811d60a6f91f923de9,0x9fa06d6f5d4b44bf944b484c7dd0d411,0x16d0659646dad0916d00a43d21d868d0,0xd198dad0c91900d198b11df5d0678d59,0x8788806d10d33d21621bf91b58d50d01,0x1deb3441d3436d36d601d1131d0131d7,0x9888d1c903690b51d16467851d1721d4,0x3d20d23d2a006b46f0d7b0951d8a8a43,0x1deb10a46d21d6a666d6846df92a90d5,0x6d37b0ec963d140dbbc933d66d0663d2,0x2d33998a8df976d89821606097601877,0x81b9a473d82d44889a4a8d43d41db8d7,0x8d580b93d49992d9960b0b83d4898b63,0x6d4493b79ab25b2993d0983d829d8d5b,0xd8888c3de5da6d7b3a23db3d6a3d8499,0x4dd2d6b6d388b6d36beb53d90d0b8e8,0xd8d6d66d33d66166656d146d0a663b3d,0x668814d309dbbd3d38889bc3df8d3aa6,0xb2b24d3f3d8999683b14d3e3d685be6d,0x80bd21d8869d31d82bf6d329d5b36330,0x1724d0977861d6799d21d3b7cb39d37d,0xc939661834d3763d098fbf6d0980b61d,0x5973d6b61d16b9d1b69685b99d366696,0x3981d27d190b5b34d36c95957d17d54d,0x874d3bbc964d33c9d6a9d36664b44d31,0xd48a869d4192b1bd09b30b2b1b47d3c9,0x177f9d0b277e9d79d8a2bd29884d2884,0xf9d0977dbbd7877d]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2 : List (List Nat) := decSt W_tab 527 [0x7a5ab6fc589,0x22fb7a5c,0x7a5ab6ed4b2,0x7a5ab621e10,0x7a5b41b714a,0x4801abe034,0x47e77fe6a8,0x59dd022474,0x22fa8145,0x4d270cdc31,0xb15a95c9e63,0x47e7951f49,0x59dd175d15,0x4803c613d3,0x4d270ce471,0xb15a95ca6a3,0x4801c118d6,0x22fecea3,0x4801c118e1,0x2bb821dd,0x4801b01d6e,0x59dd175f24,0x47e79521bc,0x47e79521b0,0x47e795224b,0x39ccd691e,0x47e7952163,0x118c2a5f,0x4801b01dc2,0x22edd32c,0x59dd17767b,0x59dd17766a,0x59dd177607,0x118c4142,0x47e9d9a12b,0x59df5bdef7,0x4801b0140e,0xaf1c704bd6e,0x4801b0140f,0xb15a94fe5b6,0xb15b20938f0,0x47deecc205,0x76fcadb5a81,0x23f3e84636,0x47e77fef2d,0x59d46f16bf,0x23f3e85d19,0x4cb592bfc7,0x5eab14fd93,0x4801ae836c,0x4d26fbf92a,0xaf1c7009314,0x4801ae857b,0xb15a94bbb5c,0xb15b2050e96,0x4801abe8a2,0x59d46eff79,0x47deecc1de,0x47deecc2a0,0x39ccd6713,0x47deecc1b8,0x8e3cab4,0x4801abe8e2,0x22e99e87,0x59d46f1684,0x59d46f165c,0x8e3e197,0x17925deb8e90,0x59dd02939e,0x17a4536dcc51,0x59dd02e3e7,0x17925dded5e8,0x23f3ece7f6,0x47ee62c9fd,0x17a4536113a9,0x23f3ed383f,0x47ee6706de,0x39cc4ed5d,0x22edc8c0,0x47e77ff164,0x47e77ff19f,0x23f3ec99d9,0x23f3ec9a22,0x23f3ec9a5d,0x4805830243,0x61bc3c5533,0x2f7a0ad9,0x1d64ffd22eb5,0x59e3f1be6c,0x1d88ead6aa37,0x59e2963e5a,0x2f6fb8ba0f,0x1d9ac628dd03]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_2 : LevelNA s11_T 5 s11_d_5_2 := levelStepA_fast (nl := 193) (nx := s11_x_4) (decHints s11_P 104 [0x91d2b82997d780b2781ad298894d40bd,0xdb4d4bd093b97d01b91d49729a4d61d8,0x7d0a4d109b4d7a7d00970991d1b70944,0x7d0596fb491d5b497971dc4db7d595b9,0x3310bb4d03db03033a4d159c4d2ad69a,0x4ad492bd249b9b983ad79390b4bd0c90,0x5ad1cbd6b1]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5 : List (List Nat) := (s11_d_5_0 ++ (s11_d_5_1 ++ s11_d_5_2))
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := (LevelNA_append s11_l_5_0 (LevelNA_append s11_l_5_1 s11_l_5_2))
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 573 = s11_d_5.length := by decide +kernel
def s11_d_6 : List (List Nat) := decSt W_tab 527 [0x9b099a0037f0,0x4b4ff55042,0xf0531e58532ea,0x74bdfe397a8,0x480237aef2,0x943b7976ccc9,0x957ed6cf2961,0x489ec4a4d2,0x943b7976a7bb,0x782bcf39aa2de,0x3a6016f0c85,0x48022f3530,0x3045fdadead,0x9440961195cc,0x308a87713b94d,0x179469cd974,0x4801b01340,0x943b7976be54,0x4801b035c5,0x4801abf8e8,0x943b7976be59,0x47e77fff5c,0x943b7976be64,0x59dd023d28,0x943c90a53e29,0x943c90a53e17,0x4802385ddc,0x24123342,0x9440969933ea,0x308a8779b576b,0x17947247792,0x480237b0f5,0x943c90a53e1b,0x48feae7f1e,0x943c90a53e26,0x5af430bcea,0xacdd353a75a,0x489eb7ec27,0x943b7976a7c2,0x782bcf39aa2e5,0x943b7aded21d,0x636015394801e,0x179469cd97b,0x943b7976ccbd,0x4801b0442e,0x943b7976ccc1,0x4801ac0751,0x943b7976cccd,0x59dd024b91,0x957ed6cf2956,0x957ed6cf6712,0x4801b05083,0x489ec4e074,0x22fabcf3,0x957ed6cfd84b,0x63601f0a91206,0x17946f5d9e7,0x957fa83bae6a,0x90cd99b9f81,0x489ec4a4c6,0x957ed6cf2959,0x489ec4a2bb,0x489eb7ec19,0x4801b0132f,0x957ed6cf2965,0x19d3a5aa829,0x4907748af5,0x2379a39e,0x3a60a1ba6f7,0x943b79f9fa95,0x96d40f79bea9,0x943b7976a7af,0x4801b01f20,0x943b7976a7b3,0x4801abe243,0x943b7976a7b4,0x47e77fe8b7,0x782bcf39ae29e,0x782be3670614a,0x6395f535379b9,0x782bcf39c1768,0x4801b1875c,0x30c0676d2b2ef,0x17ae964ee04,0x782bcfa92c2e1,0x3a6016f0c79,0x782bcf39aa2d6,0x3a6016f0a6e,0x782bcf39aa2d7,0x3a6016253cc,0x3a60a1ba706,0x4801b01388,0x4803933102,0x3ffccfa4139,0x1f158b9fb,0x4803144c66,0x179469d1934,0x943b79f9fa94,0x4801b05297,0x48022f3528,0x943b79f9faa4,0x59dd857968,0x4801b01321,0x17947465e9a,0x96d40f79bea8,0x494485d143,0x4944791896,0x96d40f79beb8,0x2f273053d7c,0x48067d0bb2,0x4c443a6966,0x250c3b1d,0x943b7aded20a,0x4801b0c1c1,0x4803140c9e,0x943b7aded20f,0x47e8e81312,0x4801b0136a,0x30b64d53e8726,0x17a9ae53e3e,0x17a9ae1015d,0xb7ea10c5,0x636015394800b,0x3045fdae0b0,0x6360153948010,0x3045fce2803,0x30468877b3d,0x51c0c7b9f5,0x9440961195c0,0x48042bc0ab,0x9440961195c4,0x48042bbea0,0x308a87713b97e,0x4801b01303,0x308a877140358,0x4801b05cdd,0x17946a9da22,0x22fac94d,0x308a87713b941,0x17946a9921a,0x308a87713b945,0x17946a9900f,0x179469cd96d,0x1794f562ca7,0x4801b012f3,0x179469cd9a5,0x90d6de5e8bf,0x179469d237f,0xb745128b,0x148eb5557863,0x179469cd968,0xb744ca83,0x179469cd96c,0xb744c878,0xb73c4ec2,0x179469cd995,0x22edc8c0,0x4801b01315,0x943d6abe5dad,0x96c219f780e7,0x493bcc7e0f,0xfbe0be916d469,0x7a5ab6ecc6d,0x943b7976a5a4,0x4801abe034,0x943b7976a5a5,0x47e77fe6a8,0x943b7976a5b0,0x59dd022474,0x4801b01d60,0x4802a1a2ee,0x4801b01d7b,0x493bcc7e14,0x4801b01e32,0x7a5ab6ecc72,0x4801b012c6,0x22fa8140,0x4801b01d15,0x22fa8985,0x4801b01d16,0x22edd2e3,0x4801b01d21,0x2ba7261d,0x4801b13713,0x4d270cdc2c,0xb15a95c9e5e,0x943b7976ade1,0x47e77feee4,0x943b7976adec,0x59dd022cb0,0x4804059ab7,0x4d270cda26,0xb15a95c9c58,0x4801abe871,0x22e99e3e,0x4801abe87c,0x2ba2f178,0x4801b012fc,0x4801b01323,0x943b7976affb,0x59dd022ebf,0x47e77ff124,0x47e77ff14b,0x47e77ff1e6,0x39ccd6919,0x47e77ff0fe,0x1176f9fa,0x4801b0133c,0x4801b01377,0x22edc8e1,0x59dd0245ca,0x59dd024605,0x59dd0245a2,0x117710dd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelNA s11_T 6 s11_d_6 := levelStepA_fast (nl := 573) (nx := s11_x_5) (decHints s11_P 2768 [0xc1d4b1d338a1d3132ba383402aa44d94,0xd2faa925b988884a3088da244128d1d2,0x88888886a230d1b84a92db2082a25800,0xa4488888b02d3a52815d12505d2e1d21,0xb6a152d2b47a48835d415da92b45834b,0x40d34da302818d0288872da98880d228,0xb862d6b2d3a600d3a2d81bd1d141bfb8,0x2d27b72d47b50d410d41405424888887,0x27b4b7a4a7cb098d2d2527b552885d4c,0xbd0d42b0d7bcbea4ca4425252883bc2d,0x94bfb39b5da913d03a960d30248d8481,0xbb32de918a4d5d143b0b3b85d2bb22d7,0xb3b95d2cb12d49ebcb1988f0d1e0d7b,0xa2b911d2b90a4b223d82b9b98f98b02b,0x8f5d002243d533d00223d222501d002f,0x6d38dad66116d6db600d2cad3068d020,0x841d50b226d57543d8b50a1e5831d662,0x97941d2793911d792a98d088dbb33023,0x63d166db931d5b1f5db956d246d253d7,0x8d01883b53d494951d24906d8494920d,0x505d8d57b76d886d0883d19a009a024b,0xd89d3d2e8d05c3d8aba8d73d0b3d5a3d,0x9d503888c6d0888e3d59a0600e3d20b8,0x9d4219d09e6d5b0c6d0983d8297b8530,0x4d59e6deb004d593b93d5939d42ab242,0x19d7b01919b3d49196b119eb86d80801,0x9d834f6d13296d5402530dd924d3191b,0x4b5479d53fad5569d38530d817d44884,0x61d399d489d537d3a90bd834524d5d8d,0x37d359d3b9d40d28eb49da9d6a451388,0x4502d53369d357d3854d3113313347d3,0x754d589d507d05505564d381d532c9d5,0x59a3d422bd2d9d24f4d52584d5874d05,0x361d317d60d03003883b74d081d6971d,0x385d7dbbd1852255050ad32b67d03fb,0xb3d12d18bb64d16b34d11ad094d3f9d5,0x391d073d3a6d0b83b84d0495b1b27d19,0x84bd113b4df905d1338a4d01112a7d38,0x4dbd0585ad51c3d111cbd3888b7d2e13,0x4ba4d78297757ebd5b7d1d4d213db91d,0x69690b5b3bd69fb423ad2442786bd717,0xb1396ad7939db0db033001690b6bdab1,0x81cd70d201f10cd8450fbd15d3987adc,0x8884cd4481b7bd48bd2305125c1d288,0x5831f188cd39a21f60b9ad11f113a503,0x1f24e7d525588acd15098cd53cd15515,0x371f3003882bacd181d599cd695ad425,0x2d9bd111882b1bbcd1794cd396ad22d0,0x7dd4d53025151b1b1bccd164d8495cd3,0x8022091f2ba5408450b1b61f5131f75f,0x46db4650df4b5bd035dc1f05b1f5a1f5,0x608d4802f08e1f1aad028aad0028d1f,0x84df0042f486bbad00612f460082df00,0xda1f07b4b442ddeb34db41dd444b491f,0x26df0885dd04dd23dd6998aad0052f42,0xd8296be1f0909887df522f097a50972f,0xf1f4459b1f42424228dd097dd1b21b2d,0x6b1196dd9902f802809ddfb47dd25b6b,0x22199dd198dd28491952dc1f1919bb1,0x133463a2f8c2f288a2fa920cd328df13,0x297add8297b55b2f253bdd36add31133,0xdd379cdd23fb3c2f84084ddd29cdd0b2,0xd49ddd284949d2f18e2f5b1bdd2adf0e,0x345cdf3d3d103f5f2f511250241449ed,0x333f4113ddf64133813f0211621dd383,0x43f0a574fdf111edf363f4843f111611,0x242478fdd7277292dd3b13f7098d31c5,0x5b30201691ed4fdd2693b23f44f2f442,0x391ed390ed22b7911d03f398b3b0db03,0xd2030188a3f28883f1cda9d28bd13022,0xde3f63ed62ed006660d3f46647de3d80,0x45d604f6164ed3aadf3f11683f9ad162,0xd252844f1e685ed6bad6634f6814f666,0xd0b229094b2b2ed7297b5295ed593f82,0x22b7979a3f92d03864f303ed2312987e,0x498ed249849b3f90d41e14799ed797ed,0x509c51c015084f511800248028d499ed,0x984ffb42244270909aed0782909d51c5,0x9d0111b4d02494f3380695959aed0695,0xd4583d3f33dd08088888061c52f6cd3b,0x8f4f448661cc3f4834408421142f3d68,0x61c8325f3815feb3a61c33dd394f3ead,0x88f61c3898bd1f433f347cdeb3b6d89e,0xb35f5a4f54dc6d853065f9955f3271c4,0x88ced078294b2be4f2edadd4ddbed583,0xf71d04d42d71c26a5f624665dd421308,0xed3c4f81e080303884bced0695981db4,0xf57dd6d018001131b3bded0355f3f4f3,0x345380b3beed0495b2b05ffb6dd64dd4,0xd2fd33b95f03fb3e3f362f3f8d031322,0xc5fb2d8888888d5f14f3c5f11f9a16a2,0x55d191ca2d338846f3d81c3c81c324f3,0x888876f363bf3f6998aad291c1d5f16d,0xe6f3d6f9988888a91ceb38e5f21f9988,0xd726da0d3827f1617f3307f6f6f36638,0xf4b4ed78867f78888abb6f5ed4b06f8c,0xd36b7f116a7f6887fd785fd1bb4b8b76,0xcb1c6e7f66d7f685b5fd686f666696b0,0xc0d04e1889fd698b3fd164b16f9cd698,0xc1c381b4b3b8b4fd112b8b4b4b26f31d,0xb9b87f3e6f3a6f44f336f0034c1c6333,0xb04f3941f3936d75d08886c1c35c1c30,0x7f41e5ac1c13025afd395b2b9b37f135,0x3132472f3053d2d8b5548f55828f4521,0x281d1c4715738d0d1c75568f0358f09d,0x8f5b4229d0d2455b4218878febd3027f,0x58cfd53fdacd6bd74de6d78f6958f599,0x88f2b7928fb8f09a8f0367d7b305efd0,0x7bfd1c8f500f153bcfd5bcd7ad41de2d,0x51df2d68f84938fe8f7d8f10dd4fdccd,0x73f8f8f7b52e1c51e1c52bdfd584d19d,0x290b257f2972982982f7b58819f5547f,0x5f8f79f0969f0575f8b5ae1c57b5849f,0xb55a9fefd889f3bed785f29de1c92f8b,0x86f1c7509f78b9f1577582f1c551f1c7,0x8fd4d1302500f88d9fd4dbed0967f298,0x2abd58001e2180022880af77f5758b54,0xfdd297dd2919f4af293af29c2d518002,0xb1b69f6af295af29402c29810f25fd29,0xaf8b588830f20afabd296fdcedaed3b4,0xaf0983b30f0ded09cdd0999f09097297,0xfabd097ed0ed3bbb0b29faaf099af098,0xed7f9f77caf09729baf7587b4b10f01a,0xb39f78eaf7daf72b6b50f17fd7eed78,0x2555254b0b5b20f12afabd79b8dd2b1b,0xaf41342245b12c29d80bf255a7f45150,0x2183bf24af40b7f42245d12c42bf0323,0xa5d3bf390bf795bf794bf03795930240,0x8fd4969a0f16bf2412b0f10f2791ed79,0x2499dd4903d2bf191bf498bf497bf149,0x9bf498f2d7f4cb45951fd9d222b0f20f,0xc222cbf4bbf5af2469a5f4822c39d228,0x791b6959fbf4248dbf6af2459e7f4b22,0x1cf590cf3b79c0f30f0fed59e9d59bbf,0xfcfd05b259dcd8addbf799bf792cf59,0x9ecd69ebf49694cf1b69693cf428d0f4,0x96986cf695cf3b49d0f50f19fd690fd6,0x3bc0f60fdfd12b26977d14dcbf49abf4,0x124548cf0fbfefd3303048da32c80324,0xb181fd4b6b130039cf847af23400c32c,0xb3c0f70f0edd190ad19199cf198cf4b6,0x42c3042c3db0cfa8f0313d0300e32c3b,0xf0364f00bb3342c3bcf4bf8af0300031,0xafb8f0074fdb0071f3998db5d391cf9a,0x3939dcf39ccf0542c3db00f0f39fbfba,0x9afd842cd0f80f19ed39fcd39f0f4b19,0x7b03953dc5d19bcf19acf39fcf39ecf3,0x9bd1d5d19bd3022b42c4e0feb90fffd1,0x1dcf4baf214142830541fb3cf00fd4d1,0x2ce0d114cfdbcafc8f001e156d8a83e0,0xcf5cfd8f1bfdf0d111e42c19d42c49c4,0xfcfcbdaf1a0fe5d111052c19f42ce0de,0x96cfeaf019e2f1987d6b114919152c19,0xe8f01f0f1963d58d1e1352c19252c191,0x7cfbbfaf]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 214 = s11_d_6.length := by decide +kernel
def s11_d_7 : List (List Nat) := decSt W_tab 527 [0x4801b012d2,0x480237b0f0,0x4801b012d9,0x489ec4a4c1,0x4801b012c7,0x3a6016f0c74,0x4801b05292,0x494485d13e,0x4801b0c1bc,0x3045fdae0ab,0x48042bc0a6,0x17946a99215,0xb744ca7e,0x4801b012c6,0x22fa8145,0x4801b012ca,0x22fa7f3a,0x4801b012cb,0x22edc898,0x4801b012d6,0x2ba71bd2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelNA s11_T 7 s11_d_7 := levelStepA_fast (nl := 214) (nx := s11_x_6) (decHints s11_P 652 [0x84a242e4d488888b1d2ca28ba148d984,0xd222502d540d2ca2888810d288c7d488,0x8815d1e205d58860d221222f4d022250,0x35d000832d022d040db1de7d00020008,0x82d022d058c1d845d008887a0042d008,0x88b0d5a0d51855d308a2d2588892d305,0x19bbbfbe1d838d180121118885d5c2d0,0x2d15f7d58da118888803d4e18f2d1e2d,0xd188880a5a0d5088f912588f0d188a1e,0x816d1e06bf2d0002e4d4cad00068d506,0x23022851d0041d2008826d00278d4022,0xd022846d221253d30220226ba5d2298d,0x73d180111cbcb50d24a8d111863d2266,0xb08d24a2118893d21189a1e122278d48,0x3d228c3d2202888d8d113e296d2f0d1c,0x180020001800ead000dbea22f3d18d,0x38f8df9155d342d0db5a181e0888b6d8,0x88814d80023888db8d8d153d326d0a0d,0xfad8b3d1827d01d1dbe917d307d159d0,0xfa871d158b9d052847d58834d1888888,0xab8b4b8b6b5bab0a58abb0d58ab05d58,0x8bbdab8b4b8b6b5b36d88888888888bb,0xd2210d24bd222b4d2223bd222888888,0x7bcb9bab8b04d2293d22241d2bbbbdb8,0x2ab8bd6dbbbbdb62d5ad2cbd24ad2888,0xb2a0080206bd000ebd0888dbcb81d94d,0xcb64d59d0007b7b66d000bbbbc2d000a,0x8dbbd5dab20d1cd001f00cd0884b5b5b,0x1212cd1118bd189b5b5bcb74d94d07bc,0xf3d1115b8b06d111fbbbab30d113cd01,0x6cd15cd13b4b2b5b5bcbbb34d107d111,0x4b2b5b5bcb84d94d15b88dfbbbab6a18]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_7 : 21 = s11_d_7.length := by decide +kernel
def s11_d_8 : List (List Nat) := decSt W_tab 527 [0x22fa8140]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelNA s11_T 8 s11_d_8 := levelStepA_fast (nl := 21) (nx := s11_x_7) (decHints s11_P 21 [0x88888888888888888888d9]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 9 := lowSearchA s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 12465872507703897343
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s12_B s10_B s10_L (by decide +kernel)
def s12_Z : List SliceDA := [(6148914691236517205,4,[1,2,3]),(18374966859414961920,4,[0,1,2])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[0,1,2,3,4,5,6,7,10,11,13,15],[8,9,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1,2,4,8,16,32,64,128,1024,2048,8192,32768]
def s12_QM : List Nat := [256,512,4096,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 2 15 12 4 16 18764998447377 281474976710655 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4]]
def s12_d_4 : List (List Nat) := decSt W_tab 527 [0x239753f2,0x22fa7f3a,0x22edc898]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 3 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 527 [0x22fa8140]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 9 [0x183011200]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 6 := lowSearchA s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 11231867380380441567
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (17361641481138401520,5,[1,0,3]) := mkSliceA (w := 4) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceDA := [(17361641481138401520,5,[1,0,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[0,1,2,3,4,6,7,8,9,11,12,15],[5,10,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [1,2,4,8,16,64,128,256,512,2048,4096,32768]
def s13_QM : List Nat := [32,1024,8192,16384]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 15 12 4 16 18764998447377 281474976710655 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := decSt W_tab 527 [0x22fa8140]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5e0]) s13_cfg (LevelNA_nil s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 6 := lowSearchA s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 12226052168178444715
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceDA := [(3689348814741910323,5,[0,2,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[0,1,3,5,7,8,11,13,15],[2,4,6,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1,2,8,32,128,256,2048,8192,32768]
def s14_QM : List Nat := [4,16,64,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := decSt W_tab 527 [0x22fa8140]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x7e0]) s14_cfg (LevelNA_nil s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 6 := lowSearchA s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 9847883369435280831
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (225176545447116,5,[0,2,3]) := mkSliceA (w := 2) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SlicePropA s15_R s15_T (3689348814741910323,7,[0,2,3,4]) := mkSliceA (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SlicePropA s15_R s15_T (217020518514230019,5,[0,4,3]) := mkSliceA (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SlicePropA s15_R s15_T (14699973487531969536,5,[0,2,4]) := mkSliceA (w := 10) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SlicePropA s15_R s15_T (3674993371882992384,4,[2,0,4]) := mkSliceA (w := 8) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SlicePropA s15_R s15_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SlicePropA s15_R s15_T (1085102592571150095,7,[1,0,4,3]) := mkSliceA (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SlicePropA s15_R s15_T (18374966859414961920,9,[0,1,2,4]) := mkSliceA (w := 8) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SlicePropA s15_R s15_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SlicePropA s15_R s15_T (868082074056920076,5,[0,4,3]) := mkSliceA (w := 2) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SlicePropA s15_R s15_T (1080880403494997760,5,[1,0,4]) := mkSliceA (w := 8) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SlicePropA s15_R s15_T (12249977906276641280,4,[1,2,4]) := mkSliceA (w := 9) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SlicePropA s15_R s15_T (12297829382473034410,6,[1,2,4,3]) := mkSliceA (w := 1) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SlicePropA s15_R s15_T (3472328296227680304,4,[0,3,4]) := mkSliceA (w := 4) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SlicePropA s15_R s15_T (2459565876494606882,4,[2,4,3]) := mkSliceA (w := 1) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SlicePropA s15_R s15_T (281470681808895,6,[0,2,3,1]) := mkSliceA (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SlicePropA s15_R s15_T (280375465148160,5,[2,0,1]) := mkSliceA (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SlicePropA s15_R s15_T (14757395258967641292,6,[0,2,4,3]) := mkSliceA (w := 2) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceDA := [(225176545447116,5,[0,2,3]),(3689348814741910323,7,[0,2,3,4]),(217020518514230019,5,[0,4,3]),(14699973487531969536,5,[0,2,4]),(3674993371882992384,4,[2,0,4]),(17361641481138401520,6,[0,1,3,4]),(1085102592571150095,7,[1,0,4,3]),(18374966859414961920,9,[0,1,2,4]),(17294086455919964160,4,[0,1,4]),(868082074056920076,5,[0,4,3]),(1080880403494997760,5,[1,0,4]),(12249977906276641280,4,[1,2,4]),(12297829382473034410,6,[1,2,4,3]),(3472328296227680304,4,[0,3,4]),(2459565876494606882,4,[2,4,3]),(281470681808895,6,[0,2,3,1]),(280375465148160,5,[2,0,1]),(14757395258967641292,6,[0,2,4,3])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_17
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[(0,0,2),(1,1,3),(0,0,5)]),(2,[]),(3,[(1,1,2)]),(4,[]),(5,[(0,0,2)]),(6,[(0,1,3),(0,1,2)]),(7,[(1,2,3),(0,0,4),(0,1,4)]),(8,[]),(1,[(0,0,2),(2,4,0),(2,3,0)]),(9,[(0,0,2)]),(10,[]),(10,[(2,1,0)]),(7,[(0,0,1),(1,1,3),(1,2,3),(2,0,0)]),(7,[(0,0,2),(1,2,3),(0,1,5),(2,0,0)]),(7,[(1,2,3),(0,0,4),(0,1,4),(2,0,0)]),(7,[(1,2,3),(0,0,4),(0,1,4),(2,5,0)]),(7,[(1,0,3),(1,2,3),(0,0,5),(0,1,5)]),(9,[]),(9,[(2,0,0)]),(2,[(2,1,0)]),(0,[(2,1,0)]),(0,[]),(11,[]),(12,[]),(12,[(2,2,0)]),(13,[]),(14,[]),(1,[(0,0,2),(1,1,3)]),(6,[(0,1,3)]),(7,[(2,0,0),(1,1,3),(0,5,0)]),(7,[(0,0,1),(1,4,3),(0,0,3),(1,6,2)]),(6,[]),(1,[(2,3,0)]),(1,[(1,1,3),(0,0,4)]),(7,[(0,0,1),(1,4,3),(1,2,3)]),(7,[(0,0,1),(1,4,3),(1,2,3),(2,0,0)]),(1,[(1,1,3),(2,0,0)]),(6,[(2,1,0)]),(15,[]),(1,[(1,1,3),(2,3,0)]),(7,[(0,0,1),(1,4,3),(1,2,3),(2,5,0)]),(7,[(0,0,1),(1,4,3),(1,2,3),(2,6,0)]),(7,[]),(12,[(1,1,2)]),(7,[(0,0,1),(1,0,1),(0,5,2),(1,6,3)]),(7,[(0,0,1),(1,0,1),(0,5,2),(2,3,0)]),(7,[(0,0,1),(1,0,1),(1,2,3),(0,5,6)]),(2,[(0,0,2)]),(16,[]),(3,[]),(7,[(0,0,1),(1,1,3),(1,2,3)]),(7,[(0,0,1),(1,1,3),(1,2,3),(2,6,0)]),(1,[]),(0,[(2,0,0)]),(6,[(0,1,3),(2,4,0)]),(6,[(0,1,3),(2,2,0)]),(7,[(1,2,3),(0,4,0)]),(7,[(1,2,3),(2,0,0),(0,5,1)]),(7,[(2,0,0),(0,4,1),(2,2,0)]),(7,[(2,0,0),(0,4,1),(2,3,0)]),(12,[(2,1,0)]),(17,[]),(2,[(2,0,0)]),(7,[(1,0,1),(0,1,3),(0,4,2),(2,0,0)]),(5,[]),(7,[(1,0,1),(0,4,2),(1,5,3),(0,1,6)]),(7,[(1,0,1),(0,4,2),(1,5,3),(2,0,0)]),(7,[(1,0,1),(0,4,2),(1,5,3),(2,6,0)]),(17,[(2,0,0)]),(7,[(1,0,1),(0,4,2),(2,0,0),(2,1,0)]),(7,[(1,0,1),(0,4,2),(2,0,0),(2,3,0)]),(6,[(2,1,0),(2,2,0)]),(1,[(0,0,2),(2,4,0)]),(0,[(2,2,0)]),(9,[(2,1,0)]),(7,[(2,0,0),(2,1,0),(0,5,4)]),(9,[(2,2,0)]),(7,[(2,2,0),(2,3,0)]),(5,[(2,0,0)]),(7,[(1,0,1),(0,4,3),(1,5,2),(2,0,0)]),(7,[(1,0,1),(1,2,3),(0,1,5),(0,4,5)]),(7,[(1,0,1),(1,2,3),(0,4,5),(2,0,0)]),(7,[(1,0,1),(1,2,3),(0,4,5),(2,6,0)]),(7,[(1,0,1),(2,0,0),(2,2,0),(0,6,4)]),(7,[(1,0,1),(2,2,0),(0,5,4),(2,3,0)]),(7,[(0,0,2),(1,4,3),(1,0,2),(0,1,6)]),(7,[(2,0,0),(1,2,3),(0,5,0)]),(7,[(1,2,3),(2,0,0)]),(7,[(2,1,0),(1,2,3),(0,5,0)]),(7,[(2,3,0),(1,2,3),(0,5,0)]),(7,[(1,0,3),(1,2,3),(0,5,0)]),(7,[(0,0,2),(1,4,3),(1,2,3),(0,1,6)]),(7,[(0,0,2),(1,0,2),(0,1,5),(2,3,0)]),(7,[(0,0,2),(1,2,3),(0,1,5),(2,3,0)]),(1,[(0,0,2),(2,3,0)]),(1,[(0,0,2),(0,0,3)]),(7,[(2,0,0),(0,0,3),(1,5,2)]),(7,[(2,0,0),(0,4,2),(2,1,0)]),(7,[(2,0,0),(0,4,2),(2,3,0)]),(5,[(2,3,0)]),(7,[(1,0,2),(0,1,4),(2,3,0)]),(7,[(1,0,2),(0,1,4),(1,2,3),(0,0,6)]),(7,[(1,0,2),(0,1,4),(1,2,3),(2,0,0)]),(7,[(1,0,2),(0,1,4),(1,2,3),(2,3,0)]),(7,[(1,0,2),(0,1,4),(2,0,0),(2,2,0)]),(7,[(1,0,2),(0,1,4),(2,0,0),(2,3,0)]),(1,[(2,0,0),(2,3,0)]),(7,[(1,0,2),(0,1,4),(2,2,0),(2,3,0)]),(7,[(1,0,2),(0,1,4),(2,3,0),(0,6,2)]),(7,[(1,0,2),(1,2,3),(2,3,0),(0,6,4)]),(7,[(1,0,2),(2,3,0)]),(6,[(0,1,3),(2,1,0)]),(7,[(2,0,0),(2,2,0),(0,5,4)]),(7,[(0,0,1),(1,0,2),(2,5,0)]),(6,[(1,1,2),(0,3,4)]),(7,[(1,0,2),(2,0,0),(2,1,0),(0,6,4)]),(7,[(2,1,0),(2,3,0)]),(3,[(2,1,0)]),(3,[(2,2,0)]),(7,[(1,0,1),(1,2,3)]),(7,[(2,1,0),(2,0,0),(1,5,2)]),(7,[(2,3,0),(2,0,0),(1,5,2)]),(7,[(1,0,3),(2,3,0),(0,5,0)]),(7,[(1,2,3),(2,0,0),(1,5,3)]),(7,[(2,0,0),(2,3,0),(0,5,0)]),(7,[(2,2,0),(2,3,0),(0,5,0)]),(7,[(2,1,0),(2,0,0),(1,5,3)]),(7,[(2,2,0),(2,0,0),(1,5,3)]),(7,[(2,3,0),(2,0,0),(1,5,3)]),(7,[(2,0,0),(0,4,3),(2,1,0)]),(7,[(2,0,0),(0,4,3),(2,2,0)]),(7,[(0,1,2),(1,4,3),(2,0,0)]),(7,[(0,1,2),(2,0,0),(1,5,4)]),(7,[(2,0,0),(0,1,2),(0,0,1)]),(7,[(1,1,2),(0,0,4),(2,0,0)]),(7,[(0,1,3),(1,4,2),(2,0,0)]),(16,[(2,1,0)]),(7,[(0,1,3),(2,0,0),(1,5,4)]),(7,[(1,1,3),(1,2,3),(0,0,5)]),(7,[(1,1,3),(1,2,3)]),(7,[(1,1,3),(1,2,3),(2,0,0)]),(7,[(0,0,1),(1,1,3),(2,0,0)]),(7,[(1,1,3),(0,0,4),(2,5,0)]),(7,[(1,1,3),(1,2,3),(2,5,0)]),(7,[(1,2,3),(0,0,4),(2,5,0)]),(7,[(1,2,3),(0,1,4),(2,0,0)]),(7,[(1,2,3),(0,1,4),(2,3,0)]),(7,[(0,0,2),(1,2,3),(2,0,0)]),(7,[(1,2,3),(2,1,0)]),(7,[(1,2,3),(2,0,0),(0,5,4)]),(7,[(1,2,3),(0,1,4)]),(7,[(0,0,1),(1,2,3),(2,0,0)]),(7,[(0,0,3),(1,2,3),(2,0,0)]),(7,[(1,2,3),(2,0,0),(2,1,0)]),(7,[(2,0,0),(2,3,0),(0,5,2)]),(7,[(1,2,3),(2,0,0),(2,3,0)]),(7,[(1,2,3),(2,0,0),(2,4,0)]),(7,[(0,0,2),(2,1,0)]),(7,[(0,0,2),(2,3,0)]),(7,[(0,0,3),(2,1,0)]),(7,[(0,0,3),(2,2,0)]),(7,[(2,1,0),(2,2,0)]),(7,[(0,0,3),(2,0,0)]),(7,[(0,0,1),(2,0,0),(1,5,2)]),(7,[(0,0,1),(2,0,0),(1,5,3)]),(7,[(2,1,0),(2,0,0),(0,0,1)]),(7,[(0,0,1),(2,0,0),(2,2,0)]),(7,[(0,0,1),(2,0,0),(2,3,0)]),(7,[(0,0,2),(2,0,0),(2,1,0)]),(7,[(0,0,2),(2,0,0),(2,3,0)]),(7,[(0,0,1),(2,0,0)]),(7,[(0,0,2),(2,0,0)]),(7,[(2,0,0),(1,4,3),(0,1,5)]),(7,[(0,0,3),(2,0,0),(2,1,0)]),(7,[(0,0,3),(2,0,0),(2,2,0)]),(7,[(0,0,3),(2,0,0),(2,3,0)]),(7,[(2,0,0),(2,1,0),(2,2,0)]),(7,[(2,0,0),(2,1,0)]),(7,[(2,0,0),(2,2,0)]),(7,[(2,0,0),(2,1,0),(2,3,0)]),(7,[(2,0,0),(2,3,0)]),(7,[(2,0,0),(2,2,0),(1,5,3)]),(7,[(2,0,0),(2,2,0),(2,3,0)]),(7,[(1,0,3),(2,3,0),(2,4,0)]),(7,[(1,2,3),(2,1,0),(2,4,0)]),(7,[(1,2,3),(2,3,0),(2,4,0)]),(6,[(0,1,2)]),(7,[(0,0,3),(1,4,2),(0,1,2),(1,6,3)]),(7,[(0,0,3),(1,4,2),(0,0,5),(0,1,5)]),(7,[(0,0,3),(1,4,2),(0,1,5),(1,6,3)]),(7,[(0,0,3),(1,4,2),(0,1,5),(2,0,0)]),(7,[(0,0,3),(1,4,2),(0,1,5),(2,6,0)]),(7,[(0,0,3),(1,4,2),(0,1,5),(2,3,0)]),(7,[(0,0,3),(1,4,2),(2,1,0)]),(7,[(0,0,3),(1,4,2),(2,0,0),(2,1,0)]),(7,[(0,0,3),(1,4,2),(2,0,0),(2,5,0)]),(7,[(0,0,3),(1,4,2),(2,1,0),(2,5,0)]),(7,[(0,0,3),(1,4,2),(2,5,0),(2,3,0)]),(7,[(0,0,3),(1,2,3),(2,5,0),(1,6,4)]),(7,[(1,0,3),(2,2,0)]),(7,[(1,0,3),(1,2,3),(0,1,5)]),(6,[(1,1,2),(0,0,2)]),(7,[(2,0,0),(2,3,0),(0,5,4)]),(7,[(1,0,3),(1,2,3),(2,5,0)]),(7,[(0,0,1),(1,0,3),(2,5,0)]),(7,[(0,0,3),(1,0,3),(2,5,0)]),(7,[(1,0,2),(1,4,3),(2,3,0)]),(7,[(0,1,2),(1,4,3),(1,2,3),(0,0,6)]),(7,[(0,1,2),(1,4,3),(1,2,3),(2,0,0)]),(7,[(0,1,2),(1,4,3),(1,2,3),(2,5,0)]),(6,[(2,2,0)]),(7,[(0,1,2),(1,4,3),(1,2,3),(2,6,0)]),(7,[(0,1,2),(1,4,3),(2,0,0),(1,6,2)]),(7,[(0,1,2),(1,4,3),(2,5,0)]),(7,[(0,1,2),(1,4,3),(2,0,0),(1,6,1)]),(7,[(0,1,2),(1,4,3),(2,0,0),(2,5,0)]),(7,[(0,1,2),(1,4,3),(2,5,0),(1,6,1)]),(7,[(0,1,3),(1,4,2),(2,0,0),(2,5,0)]),(7,[(0,1,3),(1,4,2),(2,5,0),(2,3,0)]),(7,[(1,1,3),(1,2,3),(0,1,5),(2,0,0)]),(7,[(1,1,3),(1,2,3),(0,1,5),(2,5,0)]),(7,[(1,1,3),(1,2,3),(2,0,0),(1,6,1)]),(7,[(1,1,3),(1,2,3),(2,0,0),(2,1,0)]),(7,[(1,1,3),(1,2,3),(2,0,0),(2,4,0)]),(7,[(1,1,3),(1,2,3),(2,0,0),(2,5,0)]),(7,[(1,1,3),(1,2,3),(2,1,0),(2,5,0)]),(7,[(1,1,3),(1,2,3),(2,4,0),(2,5,0)]),(7,[(1,1,3),(1,2,3),(2,5,0),(1,6,1)]),(7,[(0,2,3),(1,2,3),(2,5,0),(1,6,4)]),(7,[(1,2,3),(0,1,4),(2,0,0),(1,6,2)]),(7,[(1,2,3),(0,1,4),(2,0,0),(2,2,0)]),(7,[(1,2,3),(0,1,4),(2,0,0),(2,3,0)]),(7,[(1,2,3),(0,1,4),(2,2,0),(2,3,0)]),(7,[(1,2,3),(0,1,4),(2,3,0),(0,6,2)]),(7,[(1,2,3),(2,0,0),(2,1,0),(0,6,4)]),(7,[(1,2,3),(2,0,0),(2,4,0),(1,6,1)]),(7,[(1,2,3),(0,0,4),(1,0,4),(0,1,6)]),(7,[(1,2,3),(0,0,4),(0,1,4),(1,0,6)]),(7,[(1,2,3),(0,0,4),(0,1,4),(1,6,3)]),(7,[(1,2,3),(0,0,4),(0,1,4),(2,6,0)]),(7,[(1,2,3),(0,0,4),(0,1,4),(2,3,0)]),(7,[(1,2,3),(1,0,4),(0,1,5),(2,0,0)]),(7,[(1,2,3),(1,0,4),(0,1,5),(2,3,0)]),(2,[(1,0,1)]),(7,[(1,2,3),(0,1,4),(1,5,3)]),(7,[(1,2,3),(0,1,4),(1,5,3),(2,0,0)]),(7,[(1,2,3),(0,1,4),(1,5,3),(2,6,0)]),(7,[(1,2,3),(0,1,4),(1,5,3),(2,4,0)]),(7,[(1,2,3),(0,1,4),(2,5,0)]),(7,[(1,2,3),(0,1,4),(2,0,0),(1,6,4)]),(7,[(1,2,3),(0,1,4),(2,0,0),(2,5,0)]),(7,[(1,2,3),(0,1,4),(2,0,0),(2,4,0)]),(7,[(1,2,3),(0,1,4),(2,5,0),(2,3,0)]),(7,[(1,2,3),(0,1,4),(2,5,0),(2,4,0)]),(7,[(1,2,3),(0,1,4),(2,3,0),(2,4,0)]),(7,[(1,2,3),(2,0,0),(1,5,3),(0,1,6)]),(7,[(1,2,3),(2,1,0),(2,3,0)]),(7,[(1,2,3),(2,0,0),(0,5,1),(1,6,3)]),(7,[(1,2,3),(2,0,0),(0,5,4),(1,5,4)]),(7,[(1,2,3),(2,0,0),(1,5,4),(0,1,6)]),(7,[(1,2,3),(2,0,0),(2,1,0),(0,6,3)]),(7,[(1,2,3),(2,0,0),(2,1,0),(2,3,0)]),(7,[(1,2,3),(2,0,0),(2,1,0),(2,4,0)]),(7,[(1,2,3),(2,0,0),(2,3,0),(2,4,0)]),(7,[(1,2,3),(2,0,0),(2,4,0),(1,6,3)]),(7,[(1,2,3),(2,1,0),(0,5,3),(2,4,0)]),(7,[(1,2,3),(2,1,0),(0,5,4),(2,4,0)]),(7,[(1,2,3),(2,1,0),(2,3,0),(2,4,0)]),(7,[(1,2,3),(2,1,0),(2,4,0),(1,6,3)]),(7,[(1,2,3),(2,3,0),(1,5,1),(2,4,0)]),(7,[(1,2,3),(2,3,0),(2,4,0),(1,6,1)]),(7,[(1,2,3),(2,4,0),(1,5,1),(1,6,3)]),(5,[(0,2,3)]),(7,[(1,2,3),(2,4,0),(1,5,3)]),(7,[(2,0,0),(1,4,3),(0,1,5),(2,2,0)]),(7,[(2,0,0),(1,4,3),(0,1,5),(2,3,0)]),(7,[(2,1,0),(2,2,0),(1,5,3)]),(7,[(2,1,0),(2,2,0),(2,3,0)]),(7,[(2,1,0),(2,3,0),(0,5,2)]),(7,[(2,2,0),(1,4,3),(2,3,0)]),(7,[(2,0,0),(2,3,0),(0,5,0),(1,6,1)]),(7,[(2,0,0),(0,4,3),(2,3,0)]),(7,[(2,0,0),(0,4,3),(1,5,1),(2,6,0)]),(7,[(2,0,0),(0,4,3),(1,5,1),(2,2,0)]),(7,[(2,0,0),(0,4,3),(1,5,2),(2,1,0)]),(7,[(2,0,0),(0,4,3),(1,5,2),(2,6,0)]),(7,[(2,0,0),(1,4,3),(2,1,0),(0,6,5)]),(7,[(2,0,0),(2,1,0),(0,5,4),(1,6,2)]),(7,[(2,0,0),(2,1,0),(0,5,2),(1,6,4)]),(7,[(2,0,0),(2,1,0),(0,5,3),(1,6,4)]),(7,[(2,0,0),(2,1,0),(0,5,3),(1,6,2)]),(7,[(2,0,0),(2,1,0),(2,2,0),(1,6,3)]),(7,[(2,0,0),(2,1,0),(2,2,0),(2,3,0)]),(7,[(2,0,0),(2,1,0),(2,3,0),(0,6,2)]),(7,[(2,0,0),(2,2,0),(0,5,4),(1,6,1)]),(7,[(2,0,0),(2,2,0),(1,5,3),(2,3,0)]),(7,[(2,1,0),(2,2,0),(1,5,3),(2,3,0)]),(7,[(2,2,0),(2,3,0),(0,5,4),(1,6,1)]),(7,[(2,2,0),(2,3,0),(0,5,0),(1,6,1)]),(7,[(2,2,0),(2,3,0),(1,5,0),(0,4,6)]),(7,[(2,2,0),(2,3,0),(1,5,0),(0,6,1)]),(16,[(2,0,0)]),(7,[(2,3,0),(0,4,2),(1,5,0),(0,6,1)]),(1,[(0,0,2)]),(7,[(0,0,1),(1,4,2),(2,0,0)]),(7,[(0,0,1),(1,4,2),(2,3,0)]),(7,[(1,1,3),(0,4,0)]),(7,[(0,0,1),(1,4,3),(0,0,3)]),(1,[(1,1,3)]),(7,[(0,0,1),(1,4,3)]),(7,[(0,0,1),(1,4,3),(2,0,0)]),(1,[(2,0,0)]),(7,[(0,0,1),(1,4,3),(2,2,0)]),(7,[(0,0,1),(1,4,3),(2,3,0)]),(7,[(0,0,1),(1,4,3),(2,5,0)]),(7,[(0,0,1),(1,0,1),(0,5,2)]),(7,[(0,0,1),(1,0,1),(1,2,3)]),(7,[(0,0,1),(1,0,1),(2,2,0)]),(7,[(0,0,1),(1,0,1),(2,3,0)]),(7,[(0,0,1)]),(7,[(0,0,1),(1,2,3)]),(7,[(1,2,3)]),(7,[(2,0,0),(1,4,1)]),(7,[(2,2,0)]),(7,[(0,0,1),(2,3,0)]),(7,[(2,3,0)]),(1,[(0,0,3)]),(7,[(0,0,1),(0,0,3),(1,5,2)]),(7,[(0,0,1),(1,1,3),(2,2,0)]),(7,[(0,0,1),(1,1,3),(2,3,0)]),(7,[(0,0,1),(1,2,3),(2,3,0)]),(7,[(0,0,1),(1,2,3),(2,5,0)]),(7,[(0,0,1),(2,2,0)]),(7,[(0,0,1),(2,2,0),(2,3,0)]),(7,[(0,0,1),(2,3,0),(0,5,2)]),(7,[(2,0,0),(0,4,1)]),(7,[(1,0,1),(0,1,3),(0,4,2)]),(7,[(1,0,1),(0,1,3),(2,0,0)]),(7,[(1,0,1),(0,1,3),(2,2,0)]),(7,[(1,0,1),(0,4,2),(1,5,3)]),(7,[(1,0,1),(0,4,2),(2,0,0)]),(7,[(1,0,1),(0,4,2),(2,3,0)]),(7,[(2,1,0)]),(7,[(1,0,1),(2,2,0)]),(7,[(1,0,1),(2,3,0)]),(7,[(1,0,1),(0,4,3),(2,0,0)]),(7,[(1,0,1),(0,4,3),(2,2,0)]),(7,[(1,0,1),(1,2,3),(0,4,5)]),(7,[(1,0,1),(1,2,3),(0,1,5)]),(7,[(1,0,1),(1,2,3),(2,0,0)]),(7,[(1,0,1),(1,2,3),(2,5,0)]),(7,[(1,0,1),(2,0,0),(2,1,0)]),(7,[(1,0,1),(2,0,0),(2,2,0)]),(7,[(1,0,1),(2,0,0),(2,3,0)]),(7,[(1,0,1),(2,2,0),(0,5,4)]),(7,[(1,0,1),(2,2,0),(2,3,0)]),(7,[(0,0,2),(1,4,1),(2,0,0)]),(7,[(0,0,2),(1,4,3),(1,0,2)]),(7,[(0,0,2),(1,4,3),(0,0,3)]),(7,[(0,0,2),(1,4,3),(1,2,3)]),(7,[(0,0,2),(1,4,3),(2,0,0)]),(7,[(0,0,2),(1,4,3),(2,1,0)]),(7,[(0,0,2),(1,4,3),(2,3,0)]),(7,[(0,0,2),(1,4,3),(2,5,0)]),(7,[(0,0,2),(1,0,2),(0,1,5)]),(7,[(0,0,2),(1,0,2),(2,1,0)]),(7,[(0,0,2),(1,0,2),(2,3,0)]),(7,[(2,0,0),(1,4,2)]),(7,[(0,0,2),(0,0,3),(1,5,2)]),(7,[(0,0,2),(1,0,3)]),(7,[(0,0,2),(1,2,3),(0,1,5)]),(7,[(0,0,2),(1,2,3),(2,1,0)]),(7,[(0,0,2),(1,2,3),(2,3,0)]),(7,[(0,0,2),(1,2,3),(2,5,0)]),(7,[(0,0,2),(2,1,0),(2,3,0)]),(7,[(0,0,3),(1,4,2)]),(7,[(1,0,2),(0,0,3),(0,1,4)]),(7,[(1,0,2),(0,0,3)]),(7,[(1,0,2),(0,1,4)]),(7,[(1,0,2),(0,1,4),(0,4,3)]),(7,[(1,0,2),(0,1,4),(2,5,0)]),(7,[(1,0,2),(0,1,4),(1,2,3)]),(7,[(1,0,2),(0,1,4),(2,0,0)]),(7,[(1,0,2),(0,1,4),(2,2,0)]),(7,[(1,0,2),(1,1,3),(0,0,5)]),(7,[(1,0,2),(1,1,3),(1,2,3)]),(7,[(1,0,2),(1,1,3),(0,4,5)]),(7,[(1,0,2),(1,2,3),(0,0,5)]),(7,[(1,0,2),(1,2,3)]),(7,[(1,0,2),(1,2,3),(2,0,0)]),(7,[(1,0,2),(1,2,3),(2,1,0)]),(7,[(1,0,2),(1,2,3),(2,3,0)]),(7,[(1,0,2),(0,4,3)]),(7,[(1,0,2),(2,1,0)]),(7,[(1,0,2)]),(7,[(1,0,2),(2,0,0)]),(7,[(1,0,2),(2,3,0),(0,4,5)]),(7,[(1,0,2),(0,4,3),(2,0,0)]),(7,[(1,0,2),(0,4,3),(2,2,0)]),(7,[(1,0,2),(1,4,3)]),(7,[(1,0,2),(1,4,3),(2,1,0)]),(6,[(1,1,2)]),(7,[(1,0,2),(2,0,0),(2,1,0)]),(7,[(1,0,2),(2,0,0),(2,2,0)]),(7,[(1,0,2),(2,0,0),(2,3,0)]),(7,[(1,0,2),(2,1,0),(0,5,4)]),(7,[(1,0,2),(2,1,0),(2,2,0)]),(7,[(1,0,2),(2,1,0),(2,4,0)]),(7,[(1,0,2),(2,1,0),(2,3,0)]),(7,[(1,0,2),(2,2,0),(2,3,0)]),(7,[(1,0,2),(2,4,0),(1,5,3)]),(7,[(1,0,2),(2,4,0),(2,3,0)]),(7,[(1,0,2),(2,3,0),(0,5,2)]),(7,[(2,3,0),(0,4,0)]),(7,[(2,0,0),(1,4,3)]),(7,[(0,1,2),(2,0,0)]),(7,[(0,0,1),(1,4,2)]),(7,[(1,1,2),(2,0,0)]),(7,[(0,1,3),(2,0,0)]),(7,[(1,1,3),(2,0,0)]),(7,[(0,2,3),(2,0,0)]),(7,[(2,3,0),(0,4,2)]),(7,[(2,0,0)]),(7,[(1,2,3),(2,4,0)]),(7,[(1,0,3),(2,3,0)]),(7,[(1,2,3),(2,3,0)]),(7,[(0,0,3),(1,4,1),(2,0,0)]),(7,[(0,0,3),(1,4,2),(0,1,5)]),(7,[(0,0,3),(1,4,2),(2,5,0)]),(7,[(0,0,3),(1,4,2),(0,1,2)]),(7,[(0,0,3),(1,4,2),(0,0,5)]),(7,[(0,0,3),(1,0,3),(2,1,0)]),(7,[(0,0,3),(1,0,3),(2,2,0)]),(7,[(0,0,3),(0,1,2),(1,4,5)]),(7,[(0,0,3),(0,1,2),(1,5,3)]),(7,[(0,0,3),(1,2,3),(0,1,5)]),(7,[(0,0,3),(1,2,3),(2,5,0)]),(7,[(0,0,3),(2,4,0),(2,0,0)]),(7,[(0,0,3),(2,4,0),(2,2,0)]),(7,[(0,0,3),(2,0,0),(1,5,4)]),(7,[(0,0,3),(2,1,0),(2,2,0)]),(7,[(0,0,3),(2,2,0),(1,5,4)]),(7,[(0,0,3),(2,2,0),(1,5,3)]),(7,[(0,0,3),(2,2,0),(2,3,0)]),(7,[(1,0,3),(0,1,2),(1,5,3)]),(7,[(1,0,3)]),(7,[(1,0,3),(1,1,3),(0,0,5)]),(7,[(1,0,3),(1,1,3),(1,2,3)]),(7,[(1,0,3),(1,2,3)]),(7,[(1,0,3),(1,2,3),(2,0,0)]),(7,[(1,0,3),(1,2,3),(2,1,0)]),(7,[(1,0,3),(1,2,3),(2,4,0)]),(7,[(1,0,3),(0,2,4)]),(7,[(1,0,3),(2,1,0)]),(7,[(1,0,3),(2,0,0)]),(7,[(1,0,3),(2,4,0)]),(7,[(1,0,3),(2,0,0),(2,1,0)]),(7,[(1,0,3),(2,0,0),(2,2,0)]),(7,[(1,0,3),(2,0,0),(2,3,0)]),(7,[(1,0,3),(2,1,0),(2,2,0)]),(7,[(1,0,3),(2,1,0),(2,3,0)]),(7,[(1,0,3),(2,1,0),(2,4,0)]),(7,[(1,0,3),(2,2,0),(1,5,3)]),(7,[(1,0,3),(2,2,0),(2,3,0)]),(7,[(1,0,3),(2,2,0),(2,4,0)]),(7,[(0,1,2),(1,0,4),(1,2,3)]),(7,[(0,1,2),(1,0,4),(2,3,0)]),(7,[(0,1,2),(1,4,3),(0,0,5)]),(7,[(0,1,2),(1,4,3),(1,2,3)]),(7,[(0,1,2),(1,4,3),(2,3,0)]),(7,[(0,1,2),(1,4,3),(1,0,5)]),(7,[(0,1,2),(1,2,3),(0,0,5)]),(7,[(0,1,2),(1,2,3),(2,0,0)]),(7,[(0,1,2),(1,2,3),(2,3,0)]),(7,[(0,1,2),(1,2,3),(2,5,0)]),(7,[(0,1,2),(2,0,0),(1,5,2)]),(7,[(0,1,2),(2,3,0)]),(7,[(0,1,2),(2,0,0),(1,5,1)]),(7,[(0,1,2),(2,0,0),(2,3,0)]),(7,[(0,1,2),(2,3,0),(1,5,1)]),(7,[(1,1,2),(0,0,4),(1,5,3)]),(7,[(1,1,2),(0,0,4),(1,2,3)]),(7,[(1,1,2),(0,0,4),(2,3,0)]),(7,[(1,1,2),(1,2,3),(2,0,0)]),(7,[(1,1,2),(0,4,3),(2,0,0)]),(7,[(1,1,2),(1,4,3),(2,0,0)]),(7,[(1,1,2),(2,3,0)]),(7,[(1,1,2),(2,0,0),(1,5,4)]),(7,[(1,1,2),(2,0,0),(2,1,0)]),(7,[(1,1,2),(2,0,0),(2,2,0)]),(7,[(1,1,2),(2,0,0),(2,4,0)]),(7,[(1,1,2),(2,0,0),(2,3,0)]),(7,[(1,1,2),(2,2,0),(2,3,0)]),(7,[(0,1,3),(1,0,4),(2,2,0)]),(7,[(0,1,3),(1,4,2),(2,5,0)]),(7,[(0,1,3),(1,1,3),(2,0,0)]),(7,[(0,1,3),(1,1,3),(2,2,0)]),(7,[(0,1,3),(1,2,3),(2,0,0)]),(7,[(0,1,3),(1,2,3),(2,5,0)]),(7,[(0,1,3),(2,2,0)]),(7,[(0,1,3),(2,0,0),(2,2,0)]),(7,[(0,1,3),(2,0,0),(2,3,0)]),(7,[(0,1,3),(2,2,0),(2,3,0)]),(7,[(1,1,3),(0,0,4),(1,2,3)]),(7,[(1,1,3),(0,0,4),(2,2,0)]),(7,[(1,1,3),(0,0,4),(2,3,0)]),(7,[(1,1,3),(1,2,3),(0,1,5)]),(7,[(1,1,3),(1,2,3),(1,0,5)]),(7,[(1,1,3),(2,2,0)]),(7,[(1,1,3),(2,0,0),(1,5,1)]),(7,[(1,1,3),(2,0,0),(1,5,4)]),(7,[(1,1,3),(2,0,0),(2,1,0)]),(7,[(1,1,3),(2,0,0),(2,2,0)]),(7,[(1,1,3),(2,0,0),(2,3,0)]),(7,[(1,1,3),(2,0,0),(2,4,0)]),(7,[(1,1,3),(2,2,0),(2,3,0)]),(7,[(0,2,3),(1,0,4),(2,1,0)]),(7,[(0,2,3),(1,1,4),(2,0,0)]),(7,[(0,2,3),(1,2,3),(0,1,5)]),(7,[(0,2,3),(1,2,3),(2,0,0)]),(7,[(0,2,3),(1,2,3),(2,5,0)]),(7,[(0,2,3),(2,0,0),(1,5,4)]),(7,[(0,2,3),(2,1,0)]),(7,[(0,2,3),(2,0,0),(2,1,0)]),(7,[(0,2,3),(2,0,0),(2,3,0)]),(7,[(1,2,3),(0,0,4),(2,2,0)]),(7,[(1,2,3),(0,1,4),(2,2,0)]),(7,[(1,2,3),(2,0,0),(0,5,2)]),(7,[(1,2,3),(2,0,0),(1,5,2)]),(7,[(1,2,3),(2,0,0),(1,5,4)]),(7,[(1,2,3),(2,0,0),(2,2,0)]),(7,[(1,2,3),(2,1,0),(0,5,4)]),(7,[(1,2,3),(2,1,0),(2,2,0)]),(7,[(1,2,3),(2,2,0),(2,3,0)]),(7,[(1,2,3),(0,0,4),(1,0,4)]),(7,[(1,2,3),(0,0,4),(2,4,0)]),(7,[(1,2,3),(1,0,4),(0,1,5)]),(7,[(1,2,3),(1,0,4)]),(7,[(1,2,3),(1,0,4),(2,0,0)]),(7,[(1,2,3),(1,0,4),(2,1,0)]),(7,[(1,2,3),(1,0,4),(2,3,0)]),(7,[(1,2,3),(0,1,4),(1,0,5)]),(7,[(1,2,3),(0,1,4),(2,4,0)]),(7,[(1,2,3),(1,1,4),(0,0,5)]),(7,[(1,2,3),(1,1,4),(2,0,0)]),(7,[(1,2,3),(2,0,0),(1,5,1)]),(7,[(1,2,3),(2,0,0),(0,5,3)]),(7,[(1,2,3),(2,4,0),(1,5,0)]),(7,[(1,2,3),(2,4,0),(1,5,1)]),(7,[(2,0,0),(2,1,0),(0,5,0)]),(7,[(2,0,0),(2,2,0),(0,5,0)]),(7,[(2,0,0),(2,3,0),(1,5,0)]),(7,[(2,0,0),(0,4,1),(1,5,2)]),(7,[(2,0,0),(0,4,1),(1,5,3)]),(7,[(2,0,0),(1,4,1),(0,5,3)]),(7,[(2,0,0),(1,4,1),(2,1,0)]),(7,[(2,0,0),(1,4,1),(2,2,0)]),(7,[(2,0,0),(1,4,1),(2,3,0)]),(7,[(2,0,0),(0,4,2),(1,5,1)]),(7,[(2,0,0),(0,4,2),(1,5,3)]),(7,[(2,0,0),(1,4,2),(0,5,3)]),(7,[(2,0,0),(1,4,2),(2,2,0)]),(7,[(2,0,0),(0,4,3),(1,5,1)]),(7,[(2,0,0),(0,4,3),(1,5,2)]),(7,[(2,0,0),(0,4,3),(1,4,3)]),(7,[(2,0,0),(2,1,0),(0,5,3)]),(7,[(2,0,0),(2,1,0),(0,5,2)]),(7,[(2,0,0),(2,2,0),(0,5,3)]),(7,[(2,0,0),(2,2,0),(0,5,1)]),(7,[(2,0,0),(2,3,0),(1,5,1)]),(7,[(2,0,0),(2,3,0),(1,5,2)]),(7,[(2,0,0),(2,3,0),(1,5,4)]),(7,[(2,0,0),(2,3,0),(0,5,1)]),(7,[(2,1,0),(2,2,0),(0,5,0)]),(7,[(2,1,0),(2,2,0),(0,5,3)]),(7,[(2,1,0),(2,3,0),(0,5,0)]),(7,[(2,2,0),(0,4,0),(1,5,3)]),(7,[(2,2,0),(0,4,0),(2,3,0)]),(7,[(2,2,0),(2,3,0),(1,5,2)]),(7,[(2,2,0),(0,4,1),(2,3,0)]),(7,[(2,2,0),(0,4,3),(1,5,0)]),(7,[(2,2,0),(0,4,3),(2,3,0)]),(7,[(2,2,0),(2,3,0),(1,5,0)]),(7,[(2,2,0),(2,3,0),(0,5,4)]),(7,[(2,2,0),(2,3,0),(0,5,1)]),(7,[(2,2,0),(2,3,0),(1,5,1)]),(7,[(2,3,0),(0,4,0),(1,5,1)]),(7,[(2,3,0),(0,4,0),(1,5,2)]),(7,[(2,3,0),(0,4,2),(1,5,0)]),(7,[(0,0,1),(1,0,1)]),(7,[(0,0,1),(1,0,2)]),(7,[(0,0,1),(0,0,3)]),(7,[(0,0,1),(1,0,3)]),(7,[(0,0,1),(1,1,3)]),(7,[(1,0,1),(0,1,3)]),(7,[(1,0,1),(0,4,2)]),(7,[(1,0,1)]),(7,[(1,0,1),(2,0,0)]),(7,[(0,0,2),(1,4,3)]),(7,[(0,0,2),(1,0,2)]),(7,[(0,0,2)]),(7,[(0,0,2),(0,0,3)]),(7,[(0,0,2),(1,2,3)]),(7,[(1,0,2),(0,1,3)]),(7,[(1,0,2),(1,1,3)]),(7,[(1,0,2),(2,2,0)]),(7,[(1,0,2),(2,4,0)]),(7,[(0,0,3)]),(7,[(0,0,3),(1,0,3)]),(7,[(0,0,3),(0,1,2)]),(7,[(1,0,3),(0,1,2)]),(7,[(1,0,3),(1,1,2)]),(7,[(1,0,3),(1,1,3)]),(7,[(1,0,3),(0,1,4)]),(7,[(0,1,2),(1,0,4)]),(7,[(0,1,2),(1,4,3)]),(7,[(0,1,2),(1,2,3)]),(7,[(1,1,2),(0,0,4)]),(7,[(1,1,2),(1,2,3)]),(7,[(1,1,2),(2,2,0)]),(7,[(0,1,3),(1,0,4)]),(7,[(0,1,3),(1,4,2)]),(7,[(1,1,3),(2,3,0)]),(7,[(0,2,3),(1,0,4)]),(7,[(1,2,3),(2,2,0)]),(7,[(1,2,3),(1,1,4)]),(7,[(2,0,0),(0,4,2)]),(7,[(2,0,0),(0,4,3)]),(7,[(2,2,0),(0,4,0)]),(7,[(2,2,0),(0,4,1)]),(7,[(2,2,0),(0,4,3)]),(7,[(2,2,0),(1,4,3)]),(7,[(2,3,0),(0,4,1)]),(7,[(0,1,2)]),(7,[(1,1,2)]),(7,[(0,1,3)]),(7,[(1,1,3)]),(7,[(0,2,3)])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[]],[0,1,2,3,4,5,7,8,10,12,13,15,17,19,21,23,27,31],[6,9,11,14,16,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1,2,4,8,16,32,128,256,1024,4096,8192,32768,131072,524288,2097152,8388608,134217728,2147483648]
def s15_QM : List Nat := [64,512,2048,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 639 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[24,22,27,2,65,49,39,23,18,50,32,53,54,62,0,26],[11,63,21,44,5,20,48,25,10,38,79,211,19,33,100,304],[29,69,8,61,43,309,312,28,88,37,56,73,181,1,34,57],[72,55,322,95,179,187,423,178,107,112,78,415,40,75,115,155],[327,3,146,402,6,326,156,368,149,151,97,117,157,7,147,183],[414,162,141,163,96,140,324,137,307,154,180,343,111,173,177,171],[172,200,323,420,424,87,446,640,649,186,639,376,397,418,641,643],[647,4,658,684,35,91,144,182,325,644,645,646,648,660,685,694],[132,161,245,642,705,101,120,849,860,125,1451,214,310,395,421,449],[650,651,656,657,659,661,665,666,672,682,683,689,698,701,703,708],[709,711,713,89,90,719,129,185,1450,278,279,320,426,454,654,662],[667,677,678,680,691,697,702,704,706,707,715,716,718,725,816,817],[858,859,124,127,128,897,1110,159,379,422,652,653,663,664,675,676],[681,688,695,696,710,30,724,735,736,737,747,771,782,808,818,834],[882,884,922,937,948,136,145,1448,394,655,669,670,671,674,679,687],[690,693,699,700,712,721,722,723,727,733,734,738,740,750,767,768],[770,774,775,778,819,842,845,846,848,855,856,126,891,895,1109,1132],[1219,1340,201,1405,1452,1453,1481,249,257,1616,348,416,419,425,428,668],[673,692,51,714,720,726,728,730,732,741,742,743,744,745,746,751],[756,758,760,761,763,776,777,780,781,788,793,794,799,800,801,802],[803,805,807,809,812,820,825,832,835,844,850,852,857,861,870,872],[873,879,883,886,894,896,903,920,923,945,946,947,950,1015,1044,1104],[1119,1129,1148,1149,1181,1183,1226,1278,1281,1290,1310,1447,1454,1466,1482,1490],[1491,1532,1534,1541,1569,1585,321,344,686,717,729,731,739,748,749,753],[757,759,762,766,769,773,779,789,795,804,806,119,821,827,829,831],[836,837,838,839,121,122,847,853,862,871,875,876,877,880,881,889],[890,892,893,902,909,915,916,924,925,932,936,941,942,944,949,968],[976,997,1018,1022,1026,1028,1036,1037,1038,1042,1043,1070,1077,1078,1085,1087],[1107,1112,1116,1122,1133,1134,1151,1160,1169,1182,1209,1210,1213,1215,1221,1222],[1227,1279,1280,194,1328,1339,1357,1360,1369,1379,1382,1403,1419,1421,1429,1446],[1469,1470,1471,1472,1508,1509,1511,1520,1524,1526,1531,1548,1549,1550,1551,1567],[1568,1570,1584,1587,1589,280,1606,1614,1624,378,477,752,764,765,784,785],[786,796,797,798,810,811,815,822]]
def s15_d_2 : List (List Nat) := decSt W_tab 527 [0xd3fd45,0x310177b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelNA s15_T 2 s15_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_2 : 2 = s15_d_2.length := by decide +kernel
def s15_d_3 : List (List Nat) := decSt W_tab 527 [0x11a71eb9,0x11a59dea,0x666916,0x11a6c843,0x13a0004,0x719d5b48,0x6731fb,0x719c30ef,0x4f57d347,0x5193ed7d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelNA s15_T 3 s15_d_3 := levelStepA_fast (nl := 2) (nx := s15_x_2) (decHints s15_P 6 [0x824df3d80e24d]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 10 = s15_d_3.length := by decide +kernel
def s15_d_4 : List (List Nat) := decSt W_tab 527 [0x4e8838bb,0x4e968007,0x22eb2983,0x1b5a0465,0x4e883944,0x1bf29409,0x1b21dd49,0x1b21d318,0x1fa2fc1a3,0x14bb9893f,0x1b0cace4,0x1b0ca2b3,0x1ce9121b8,0x1b8bbac6,0x1a348ccc,0x2d41e8abb,0xa1b30cacd7,0xd1685eec,0xd16854bb,0x11a58f81,0xa1b30b2c08,0x59de08f382,0xd2d1657f,0xd176d446,0x1b9cecc9,0x4ec4faae,0x1c573972,0x1c572f41,0x477087a0a,0x1a348360,0x1b6596dd,0x1a348ca2,0x2859a9e14,0x1b4696f56,0x1b65ad82,0x1a632a4d,0x285c93bbf,0xd196fc97,0xd196f266,0x719c2286,0x1d3c12f5,0x1a632df4,0x1a5ef12d,0x719c30c9,0x1a49f64e,0x718735ea,0x68ce1841,0xa1b30c5661,0x4fbdeca0,0xa21302e966,0x4eeb1e97,0xa21301bf0d,0x1a350f08,0x1a7ceb67,0x1a6313f3,0xd1b05545,0x1e64a1d6,0x1a7e6211,0x1e68deb7,0xd1b06bea,0x1c5b7860,0x1e68f55c,0x1a7c992b,0x1a7c9736,0x1a6329de,0xa5f85ca6,0x1a7d8bf9,0xd38f3496,0x1d404fd6,0x231c714e,0x1bcb629a,0x1a632ad6,0x357290827,0xd38f4b3b,0xd1720958]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 10) (nx := s15_x_3) (decHints s15_P 27 [0xb25d35d88874d88b5d880e80e80e24d,0x35d45d1b815d84d2b8b5d]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 75 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := decSt W_tab 527 [0x371d50dd9b3,0x370e98213be,0xa34d15d580,0xa34d15aa45,0xa34d1593a7,0xa34d159ff9,0xa1b30b1de7,0x3700f64c3a9,0x37021458e8c,0x48c19d3940,0xa34d5da09a,0xa1c481ff17,0x37020dba4d9,0x47e780cd3d,0x36037068c4,0x36037068a9,0xe4fbdf97ab5,0x781a646f217,0x3ad183223e,0xa224fbf306,0xa224a2f491,0xa224746d87,0xa2248ddac5,0xa1aa6b4e76,0x10d6b78c0c3,0x360c29a542,0xa224c0925e,0xa1c4c5ccfa,0x10d85d33f47,0x4e94e304,0x47df0f285c,0x360382d640,0x954a6da5a4b,0x4fb1ff67ea6,0x38a32e569b,0x384c9213b0,0x360cb69781,0x954a6dea14f,0x954a70d2855,0x954a6de8ab1,0x35f1fdabc1,0x384bf12509,0x4fb289620a0,0x3ea29bb751,0x37095af5a9,0x38a3329d9f,0x38a36124a5,0x38a3328701,0x35f1fdaba6,0x35f1fdb9ed,0x23f3dcb3d7,0x954a6e71d1f,0x3603a32051,0x3603748cf1,0x38807bd7ee,0x38848a33ec,0xa1bd068fcc,0xa1bbf73f58,0x38807bd7f2,0xa1bbc8abf8,0x38804d4492,0x35f1feb06c,0x35f213e0cc,0x59dd185c4b,0x566e9b8bd5e,0x23f5f5c324,0x3604c363f9,0x3603a32036,0x3603748cd6,0x47e79645a7,0x3284b4d88ff,0x3603ef67ee,0x3284ad2a3cc,0x3603748379,0x3295943b64f,0x3284306a18a,0x3284247edfd,0x3284b014139,0x3284baac461,0x3284221e2c7,0x3284b01412d,0x3603a3201c,0x37dad861ff,0x411a8592e8f,0x37af39c214,0x365244c2bc,0x365222dbb4,0x3651f4630c,0xe9807453a2,0x4847dc2ec2,0x8593a3a0f99,0x22cc39cfb7d,0x36eefc177b,0xa1bc4386b2,0xa2b00989cc,0x36eefc25b2,0x5ada00a131,0x22cc39c8e62,0x22cc39c8847,0xa1b30b1dc3,0x360c29b37e,0x36dd9a95ed,0x360c2a9176,0x208fb64d6d7,0x5ada010a2e,0x209de365f01,0x3603ef6775,0x48e47e5f52,0xa1c4fce426,0x48e4938da8,0x48e493878d,0x4808b4e770,0x17ec32235dd9,0x361336e898,0xa1bc3b0f12,0x36dd9a5a73,0x360c2e1720,0x208fb685c81,0x38e050860f,0xa224eaf52b,0xa22478879c,0x360374837c,0xa1bc3b1737,0xa1bbc8abb3,0xa29e9b1e40,0xa1bbc4770e,0xa29e96e99b,0xa1b30b94df,0xa1c481fef3,0xa1c47dca4e,0x360c2ad983,0x208fb651ee4,0x36dd9ea77d,0x360c3edb4b,0x208fb7920ac,0x208e14d292e,0x59dd17ce40,0x208e14d2313,0x35e96a8422,0x208d8a4c983,0x59d46f6e95,0x208d8a4c368,0x23f3ecf233,0x23f4d15464,0x208fca1b3ab,0x2090279a5ec,0x360c29ab61,0x62c90682bc2,0x59dd039b10,0x62c763c2e29,0x73b9e86e069,0x73ab2fb1a74,0x739f30e0b0f,0xa5242d362f,0xa5242d1f91,0xa5242d2be3,0xa1b30b1ec7,0x739d8ddca5f,0xe4fbdf97ad2,0x781a6472dca,0x3ad183225b,0xa224fbf323,0xa224a2f4ae,0xa22474a93a,0xa2248e1678,0xa1aa6b8a29,0x10d6b78fc76,0x360c29a5cb,0x3712c63131,0x3986a1c64c,0x3986a1d29e,0x360d0f95f6,0xe4fbe011e54,0xe4fbe2c48dc,0xe4fbdfdab38,0xe4fbdfdb78a,0x35f1fdac9a,0x398600d7a5,0x781aee6cfc4,0x39861a3473,0x781af002c92,0x3fff90b6a9,0x3fff90c2fb,0x662606105a9,0x37c08ec884,0x3ad187695f,0x3ad1b5f065,0x38687f4469,0x3ad18752c1,0x3ad1875f13,0x35f1fdac9b,0x35f1fdba57,0x35f2171725,0x23f3dd8e0d,0x8593aac7b54,0x85939edc7c7,0x411a8597ed8,0x365222dbdb,0x3651f4b355,0x36520e2093,0xe98074a3eb,0x37da87dd70,0x37da87e785,0x1b21dd42,0xa1bcb5f26d,0xa1bcb5febf,0xa39b954fc1,0x37da87eba7,0x5bc58c6726,0x37daa14875,0x5bc5a5c3f4,0x411a85911bd,0x411a8590ba2,0x3711e5ab34,0x3711e5a103,0x37121001af,0x274a27400be,0xa1b30b1e9b,0x360c29b3c8,0x360c431096,0x4191ba08d7,0x37b8fe063f,0x1b0db55d1da,0x3ada3c7598,0x3ada3f2b21,0x37b8ff2eaf,0x1b0ddb8106a,0x37ba08ff9c,0x37ba090bee,0x37b7a29228,0x3cec32ec2d6,0x37b7a29eea,0x35f1fdba2b,0x3c9daf006cf,0x37b7bbfbb8,0x35f21716f9,0x3c9db09639d,0x35e95dcc06,0x23f3dd3379,0x59dd02281f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelNA s15_T 5 s15_d_5_0 := levelStepA_fast (nl := 75) (nx := s15_x_4) (decHints s15_P 43 [0xbf3d64d64d91df3d324d3824d24d869,0x5d15dc1d74d74d0b50d50d7ec9b5d94d,0x4d50d825d50d50d1b2b50d50d52d52d1,0x8825d0b25d8]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := decSt W_tab 527 [0x2aa9cfc5d2b,0xa2ed1f175d,0xa2ed4d9e63,0xa2ed1f48a7,0xa1b30b59e1,0x2aa82cc5811,0x360c2dd6b2,0x59dd022821,0x365222dbbf,0x35f1fdaca0,0x59dd022823,0x2aa9cfcc60b,0xa2ed1f011b,0xa2ed1f427b,0x2aa8bb83dec,0x2aa8bb8545b,0x37af17f5bd,0x36cd72404a,0x1afefca0be5,0x37aee93d85,0x37aee9479a,0x1b0cacdd,0x36cc1b11bc,0x36cc1b078b,0x36cc456837,0x1e4f66212b6,0x36d1c88e90,0x36d1c8f78d,0x1aff0a22cb8,0x36ccf31bea,0x36ccf3283c,0x36cc16cb6e,0x1e6b31f0768,0x36cc16d8f5,0x35f1fdb9b0,0x1e4f6338374,0x36cc3035c3,0x35f217167e,0x1e4f64ce042,0x35e95dcb8b,0x23f3dc3644,0x365222f665,0x35f1ff23ab,0x13168094386,0x38b4a543fd,0x38b4a52d5d,0xa1bd1fe673,0x1b8bbaaa,0x38bbe11b76,0xa1bd1fe66d,0xa1bbc8a1f0,0xa475b29fdf,0x38b4a52d61,0x5c9fa9b326,0x6f43125b16c0,0x59dd03b5d3,0x5ca075130b,0xa272fcf3ab,0xa1bbc920d0,0x36cc1b7ab2,0x360c2e54af,0x360c2de25d,0x59de08e4f3,0x1af1e6a5622,0x1af15acbbfd,0x1af15acc612,0xa272fc8aae,0xd1685ee5,0xa272fc7410,0xa272fc8062,0xa1b30b1d9f,0x1af15acbbd0,0x6f43125995f1,0x1845fdaf123f,0x1afefca8b87,0x1af2fdd6584,0x1af2fdcf332,0x59de08e519,0x1b1fb398ae9,0x1af31b34b71,0x1b1fb398af0,0x377a387bd3c6c,0x59dd023504,0x59dd1b91d2,0x59e2bc6eb5,0x5b7fc1bf6b,0x41bc7c5fa4,0x35f2811483,0x35f2810a52,0x250261ca5f,0xa1bfac85c2,0x61df25b321,0x38d9611f6e,0x59e0913b18,0x59e091476a,0x360c2f207c,0x360c2de25e,0x1ede23813f82,0x14f9eac54887,0x360df78606,0xa1bd92522e,0xa1bd925228,0xa1bbc8a22d,0x39a030f356,0x39a030fd9c,0x5d8b35791b,0x35f1ffb7e7,0x59dd043366,0x7b78f6d82da,0x35f1fdb9e7,0x578df25d0e7,0x35f21716b5,0x578df3f2db5,0x23f3dca77d,0x10d7ce3f0b2,0xa1be226805,0x3ac8cdff8f,0x5eb3d27b0e,0xa224790704,0xa224a766ed,0xa272fcb5e9,0xa22478c949,0xa22478940f,0x10d74a02c27,0xa1bbf780b9,0xa1bbc8e315,0xa1bbc8addb,0x35f285471b,0x360c2df01c,0x360cb14f0b,0x35f285557f,0x59dd89d0fe,0x360c43bca5,0x35f217c319,0x59dd1c3e98,0x250b05f565,0x10d7d04c804,0x662c83065d9,0xa224a2f53e,0xa224a73bb2,0x10e3409fd34,0xa224789e0e,0xa2247893dd,0xa224a2f489,0xa1b339bb65,0x10d74472db2,0xa224a72514,0xa224a73166,0xa21301b0bf,0x10dd40f230c,0xa2264eecf8,0xa224746547,0xa1b30b2c23,0x10d74189e70,0xa2256a21d4,0xa22478948e,0xa224789404,0xa2248dc215,0xa1b32488f1,0x10d7431fb3e,0x10d6b78b04b,0x23f3dc0f2f,0xa224791fb8,0x10d75522911,0x10fbc995554,0x37c9481bb3,0x4019bcb02f,0x360d5ef662,0x360d5f0d07,0x1af300b9a2b,0x360c5c895d,0x360c5c7f2c,0x360c584265,0x5a3d275725,0x360c584282,0x35f22c57ed,0x360c2defea,0x360c585096,0x35f22c570a,0x59dd30d289,0x35f2175c90,0x360c4355b7,0x35f2175c2b,0x59dd1bd7aa,0x3649545e3f,0x5a3458d9be,0x2453d2228a,0x2453d21c6f,0x38d7b917c6,0x3651f44c64,0x5a3cf8c7e3,0x36520da932,0x5a3d1224b1,0xe9807436d0,0xe9807430b5,0x360c29b340,0x360d49c3f0,0x360c43100e,0x360d49d042,0xa1b30c1063,0x3a576095d7,0x3a2bc1f5ec,0x38664fde92,0x1af75a34f02,0x3651f43f1d,0x3651f4ad28,0x36520e1a66,0x35e95e346e,0xe980749dbe,0x35f21787aa,0x35f3374432,0x3a57609fec,0x1c57396b,0x6625f807fac,0x6625f80757b,0x6625faad627,0x66256f182f6,0xa1bdeb4e96,0xa1bdeb5ae8,0xa6186e0828,0x38662140b6,0x38664fde61,0x390c11217e,0x1af75a35917,0x3651f44849,0x3651f43e18,0x365222dba1,0x35e972f5a9,0xe980895ef9,0xad86432559,0x3c6bbc4cab,0x328424804a2,0xa1bcf9c28a,0x3866215756,0x1b6596c1,0x35f2308fd0,0x35f230859f,0x245ca09de2,0xa1bcf9d92f,0xa2732b2859]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelNA s15_T 5 s15_d_5_1 := levelStepA_fast (nl := 75) (nx := s15_x_4) (decHints s15_P 101 [0x8804d96d50d804d50d50dc1dc1d1e45d,0xd83ad50d2ad2e50dc996d50d04d0e50d,0xa4d50d8a6d2e50dc91cd900c868d0b3a,0xdc00cd6d8d6d8955d8c6d0a8a4d1ba6d,0x1e50dd6d7b68d3b2ada6dc9c6d900c55,0xd8e6d50d50d1baaaa8d00c5ad50d8a6d,0xe50d4b50d50d0be6d8f6d1be6d88d50,0x4cddbb6dbba6d83cd50d2cd1e50d2b]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := decSt W_tab 527 [0xa1bbf75585,0xa1bbf74b54,0xa1bbf30e8d,0xa213304e29,0x38664ff501,0x1b65ad66,0x38a3613b4a,0x1af1e98f3cd,0xd196fc90,0x365222dba9,0x1a6329bc,0x365222dbc3,0x1a631f8b,0x1a5ee2c4,0x365222dba3,0x719c2260,0x35f22c4985,0x35f22c57ee,0xa1bbc8bc12,0xa1bbf31cbe,0xa1b339c98d,0x35f22c570f,0x35f2175c6f,0xa1bbde21df,0xa1b324ceae,0x35f2175c30,0xa1b339bb64,0xa20a61d102,0xa1bbf30eaa,0xa20a61d0c2,0x3649545e44,0xa355cefd74,0x2453d21c65,0x35f22ea7e6,0xa1bdd61e31,0xa5eccf683d,0xa1bcf9c284,0xa1bbc8a1c6,0xa4272eb338,0x38662140ba,0xa1bed0280e,0xa355fd847a,0x38687f5b0e,0xa1bcf9d929,0xa1bbf73f71,0xa4275d50e3,0x38664fde65,0xa1bbf7be7b,0xa2732b9156,0xa2732b11bb,0xa2732b1e0d,0xa21301b0a4,0x1af75a34ed5,0xa1bed03eb3,0x12735330845e,0xa1bbc47f4b,0xa21301bee7,0x3651f44c69,0xa1bbf74b7b,0x59cd3166bb9,0xa1bbdddc19,0xa2131b1bb5,0x36520da937,0xa1aa6bb105,0x35e95e3e87,0xe9807430ab,0xa1bbc9eca4,0xa1bbc8ae86,0xad8efc61ea,0xa1be990e9f,0xa1be72eab6,0x12735301e794,0xa1c30d070c,0xa1b30b2c22,0xa1aa88e824,0xa1bbc47f68,0xa1aa88e7e4,0x35e97b7566,0xa355cee6d6,0x23f3f93387,0xa1bbc9398b,0xa1bce49018,0x35f337526e,0x383a7e7eb1,0x31643d99d4d,0xa1bcc6f243,0xa1bbde7228,0xa1b3251ef7,0x35f217ac79,0xa1bf5c0b5f,0xa1b32488f0,0xa1debef436,0xa1bbdddc36,0xa1debef3f6,0x361db18178,0xa355cef328,0x24282f3f99,0xa1bce49c6a,0x383a97db7f,0x31643f2fa1b,0x23f3dc0d20,0x1232be791c,0x35e95e7a3a,0x1232bdf55c,0xa1bcfe09b4,0x386eefd6d5,0x3163b39af28,0x38204e7016a,0xa1b444b683,0x26796d94f6,0x4d734f1b2e3,0x3164c97aae7,0x1543ef1ece74,0x35f200587e,0x360eda3bf0,0x360f027f58,0x5fb0ccc543,0x59d8a7a9b7,0x23f8c636bb,0x44f088d448,0x38d79890b6,0x6bc2b19b467,0x360f01d05d,0x360c29b49d,0x3bbd0ef695,0x5fa8137214,0x3d571cf05b,0x3d57153c35,0x35f1fdbab3,0xf5d17e1d434,0x360eda3bf7,0x3b6e8b09ee,0x5f598f856d,0x360c29b49f,0x3a8303661a,0x41df5d73a0,0x3a82ff43f8,0x3164c92f076,0x126fcf41ca,0x35e97b7570,0x126fcf3baf,0x41e816c6d0,0x31643d99d45,0x360d676e17,0x23f3fcbb38,0x5c62944074,0x59d7a964fb,0x23f8252d55,0x2b6a4c51a1,0x59dd04f0ca,0x23f99a0e65,0x360d677a69,0x5c62ad9d42,0x37fd869531,0x5be88b10b0,0x360c43109f,0x3a8303726c,0x3a8318a0c6,0x3164cac4d44,0x7deb121ad8,0x361db18182,0x7deb1214bd,0x31643f2fa13,0x360f028baa,0x242831a2f8,0x5fb0e62211,0x5a0cff8c59,0x242d1e195d,0x2b6a65ae6f,0x59df0fa162,0x282d9b974d,0x3163b39af20,0x59d656566f,0x16382a4d10,0x26796d9b1b,0x4d734f1b908,0xc22f1dacf70,0x23f3de4b71,0x1236f69fa0,0x554eb81694f,0x23f3dd68ff,0x1235f85ae4,0x23f3ddeece,0x59d658b9d6,0x59dd04f2d9,0x1237a8966f,0x163d14ee19,0x23f99e4b46,0x12363c22d9,0x3603def162,0x35f963ebcc,0x1af278d86b3,0x48c19d38f8,0x13167e37409,0x3686ba55a5,0x36044ca2cb,0x36044cb94e,0x49a46b855c,0x3607d7f1c6,0x3686babe97,0x36865061ed,0x36cc1afb39,0x36cec9ec78,0x1af278defb0,0x48c27559cb,0x3603de7f00,0x48c27563f0,0x48c19adfb6,0x3603858837,0x47e795c814,0x47e782b72a,0x360376f9d8,0x360383b231,0x360c2dd5e9,0x3603a32039,0x36037606e9,0xa1bbc8a211,0x35f1ff7e48,0x35f1ff248e,0x36865d1a82,0x1af989547e5,0xa273448103,0x1afaa0c2b57,0x1af2fdce604,0x1556451b13d,0x368650a16e,0xa1bff8cd94,0x11e3b8629f03,0x360c31714f,0x3686506224,0x3889068d96,0x36139c9db0,0x36865d1a9d,0x368650a37c,0x360c2e170f,0xa224c195af,0xa224c09467,0xa224c0ab01,0xa224c23850,0xa224c09461]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelNA s15_T 5 s15_d_5_2 := levelStepA_fast (nl := 75) (nx := s15_x_4) (decHints s15_P 84 [0xd8a8d50d87ad0e50d85cd50d8fd0e50d,0xad2b50d50d81bb8dc92b8fd88b8dc97a,0xd50d50d0b0bb8d80b17dc91b07d0b0b8,0x6ad7cdcb0b07d7cd5addb4cd8eb3cd07,0x10c88adf00c8b6cd0aaba8dcb7ad8bb,0x75d89cd9cd50d9fd886d9fd8c8d4b65d,0x75d875d8]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := decSt W_tab 527 [0xa22478878b,0x10e086b46ad,0x36865d30f4,0x3d718d64e2,0x36865d1a6b,0x36865d2ee3,0x3686507841,0x360c2debd4,0x1556451c7bc,0x368979e625,0x36867eff47,0x360c5c72da,0x15564804ec2,0xa1bc128dcf,0x36867eff48,0x3686507a51,0xa1bc10c4d8,0x1af98955e8a,0x99c7cf01429,0x1316822b2e0,0x1a7c990f,0x13167e321cd,0x13167e31fd8,0x13170c296b6,0x3603a33664,0x6625fc87605,0xa1bc10ae4f,0xa1bc10c2c7,0xa1bbc8b7fc,0xa2475deac4,0x3686507846,0xa1bffd0a75,0xa2734497a8,0xa1bdefa41e,0x328426173f1,0xa1bffd211a,0x368b657c19,0xa1bc10c4d2,0xa1bc10ac5a,0xa1bbf73f02,0xa2478c71ca,0x36867eff4c,0xa524752c84,0xa1bc11b7b7,0xa1bc10b66d,0xa1bbc8aba2,0xa2475dde6a,0x3686506bec,0xa1bbc476fd,0x36864c3747,0xa1b30b71e0,0x35f1fdff62,0x1554a21891a,0x368650f9f7,0x36876c5084,0x316d82c458a,0x1398cdf3820,0x3686506355,0x368a2bca65,0x155682d19e0,0x36866167a7,0x360c3edb3a,0x1556462b722,0x3164cdf1f90,0x35f212e3bc,0x1554a36bfa4,0x3686506bf6,0x1554a36b989,0x3164cdf1d85,0x35e96a8411,0x155418e5ff9,0x59d46f4b96,0x3164c9712ba,0x316d82c4582,0x23f3eccf34,0x360ed81eb0,0x35f1fdff6c,0x23f4894973,0x1fc780ee3a56,0x37ba554970,0xa1be7729a4,0xa1bbc8a25d,0xa73855f1be,0x3b77487f40,0x59dd049636,0x3a602ad241,0x99d3423d05f,0xa275236054,0x1af272392cd,0x1af2723a950,0x47e77ff325,0xa273056530,0x59d8a241060,0xa1c481fecf,0x1af27239d00,0xa1c54d5eb4,0x1b383d9e316,0x1af27c8db3a,0x1af2fdce79a,0x942c2cef36e,0x493bbfc58a,0x4802a1ab52,0x493bbfcfd5,0x48027b8769,0x59dd05c0db,0x4801ad3a30,0x360f0afb27,0xa1bea5c74f,0xa1bbc8a233,0x3bd73f1245,0x35f1ffc441,0x59dd043fc0,0xc46e57f30db,0x47e796394d,0xa225e4fd21,0xa1bd3516ed,0xa225e4fd06,0xa224788817,0xa4a151400b,0xa22482486f,0xa224824874,0xa1c4b09c95,0x10d85be0ee2,0x484777039f,0xa2269f73ad,0xa22483ddff,0x10d8680ff50,0x59d3ba02402,0x10d85a06cf7,0x47e795a0ff,0x10d86ab601a,0xa2247887e5,0x10d74199db4,0x3606a24350,0xa1bed464fa,0xa1bed47b94,0x3607d79f6e,0xa1bbc8a234,0x3c3735a54a,0x360c29abb2,0x59dd0441cf,0x36086361cf,0x360dc4ab7a,0x360dc4c21f,0x493bee6d5a,0x48478bb45a,0x48478bae3f,0x3603836237,0x48061fce54,0xa1c481ff6c,0xa1b30c62bb,0x360581fef4,0x4c21443dc3,0x3603748398,0xa1bd5f77a2,0x498a724fba,0xa1bd5f8e47,0x3937afaac9,0x390d795a47,0x1bcb627e,0x3604f63ea7,0x3603a33786,0x4b01935f40,0x99d3423e704,0x1af27523078,0x1af275246fb,0x484776862a,0x3603a36fca,0x360370957a,0x484776bfa8,0x3606122d6e,0x1f6f47bc8fc,0x36039eed27,0x4847a51755,0x47def5aca5,0x3603a3363e,0x4847a51b89,0xa1c68f7ba5,0xa1bd351f12,0xa1bbc8ac2e,0xa4a1514a15,0xa1bbc47789,0xa4a14d1570,0xa1b30c9214,0xa4a21cac02,0xa1cc0a2a4d,0xa1bbc8a24f,0xa4f88e7fa0,0x3937810d22,0xa1c603fd31,0xa1c54d7740,0x498a724fbe,0x38a4c97408,0x393bbe06c7,0xa1bd5f8e41,0xa1bbf73ffa,0xa4f8bd1d4b,0x3937afaacd,0xa2752376f9,0xa273063516,0xa27306351b,0x59d8a242705,0xa1c4b09c7a,0x1af27523aab,0x484776cc0a,0xa1bbd4c7b6,0x59cd2f045fd,0x59cdbcfbcdb,0xa1c4936db1,0x360385fb33,0x48478bae35,0x47dfda0cbd,0xa1bbd344ad,0xa1c8f1afea,0x35f4423d55,0xa1c4820008,0xe85a73dc1f7,0xa1c54d6926,0x360655ed19,0x3603748de6,0xa1c5804365,0x360472d0e7,0x59cd2f0dc0c,0x59cdba1b577,0xa1c8155c81,0x47e7959ef0,0x480a8bdf30,0x36038636e6,0x480a8b5b70,0x31655616bd4,0x498a43bc5e,0x4a3015e07d,0x1541b930d93a,0x3e1fbfe1dd,0xa1bbc57e57,0x35eb88f262,0x3e1fbbad38,0xa1b30c2b26,0x23f606b083,0x3603751b8e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelNA s15_T 5 s15_d_5_3 := levelStepA_fast (nl := 75) (nx := s15_x_4) (decHints s15_P 76 [0xb857d8881b47d882b75dd8dc9badbad,0x9d09d50d8880bbcd110c88d8d80b57d8,0xc907dfb50d77d80e19d50d84a8b6d090,0x8da7d98d0980b87d8cad50d87d50d50d,0xd31377d0b4a888cad50d0965da7d83ba,0xc8]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := decSt W_tab 527 [0x3164c971314,0x3e1fc06fd9,0x35f2014f86,0x35f2015195,0x3b88c7de46,0x3b88bb2fe4,0x4a6d272ceb,0x47e796facf,0x4ed28a179a,0x29f34082f4,0x4f5e1f446f,0x298a9096a5,0x4e7b4903de,0x4dd58bab47,0x36038588cc,0x49f304a059,0x49f3049a3e,0x31655616bcc,0x507549b06a,0x4a3015e6a2,0x47e797809e,0x360c2d4d2b,0x360c2d4f3a,0x3b88c7dc3b,0x3b88b6fb3f,0x4079af18de,0x59d6ffd997,0x17951f4c68,0x360c2dd668,0xba55e1b26ea,0x35f1fdb490,0xba543eb0512,0x35f20157bd,0x2e842cdd29,0x23f606b6a8,0x59dd050142,0x17989d79db,0x23f9bbf56d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelNA s15_T 5 s15_d_5_4 := levelStepA_fast (nl := 75) (nx := s15_x_4) (decHints s15_P 1 [0xc8d]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := ((s15_d_5_0 ++ s15_d_5_1) ++ (s15_d_5_2 ++ (s15_d_5_3 ++ s15_d_5_4)))
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := (LevelNA_append (LevelNA_append s15_l_5_0 s15_l_5_1) (LevelNA_append s15_l_5_2 (LevelNA_append s15_l_5_3 s15_l_5_4)))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 998 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := decSt W_tab 527 [0x761132e3179d,0x761132e323ef,0xebb52f29d05ef,0x7041e7ee4f7e,0x9b099a004231,0x713c29a2d8939,0x713e5999555b0,0x713e599957056,0x713c1c8c14605,0x1502bc99b107b,0x1502bb8286a1d,0xa34d1593a0,0x713c1c8c1042c,0x713c1c8c1107e,0x713c1ae90da15,0x713e599955594,0x6f43125987d0,0x37021458e87,0x713d3be436902,0x713d3a4133299,0x943b7976c2e2,0x14dee9936203a,0x713c242f04963,0x1502bc0e1bd66,0x713d3be4341eb,0x1502bc0ee75fd,0x14d03a1b635fd,0x1502bb830e5ed,0x14cf1a37aa50d,0x713c1c007b0ff,0x1502bc0e1bd51,0x1502bc0e1bd4b,0xa34d1e0f70,0x1502bc0e1bdbb,0xa1c481f4cc,0x37020db9a8e,0x71582b9cc717b,0x71582b9cc7180,0x713c1c007bb45,0x713d3be434c32,0x6f3137077e6e,0x713d3a413200f,0x6f311cd7524b,0x713d3be4341fd,0x954a6e70477,0x4a41736b04,0x6f3138563d2e,0x14cf1a4c96e18,0x3604c34b51,0x6f323401c62e,0x964440c6668c,0x70f230bfa2b5,0x22ac4e84f3cbd,0x6f36bc5ace20,0x6f4312599e40,0x4307d8b4ee60d,0x398600c944,0x14cf36062067f,0x72c4fd29c7d3,0xbcb5cb64086e,0x6f4b48d0d6ab,0x72b31047595d,0x57d392ba576ec,0x6f48ba8577e6,0x70ce2b8ad602,0x6f4312aa22c0,0x6f0dcef42b5b,0x22ac41766254b,0x14dc92e4aac5d,0x14dc91cd805ff,0xa2247456e6,0x22ac416de9fcc,0x22ac416f80d0a,0x22ac3f412c053,0x22ae7df173bd2,0x6f4309b9b85f,0x6f4312882517,0x14cf192326b6f,0x14cf19203e465,0x14cf1921d51a3,0x14cdf93e1c0b5,0x6f0d2932fee3,0x6f0d2961944d,0xb8fdf79bd4e8,0x6f0d5db976ef,0xb8fe2bf3b78a,0x4a03011a2327,0x4a03011a1d0c,0x6f3139c71098,0x6f31f6f4bcbc,0x14dc997073cda,0x22ac49111fce7,0x14cf22656846a,0x703e7f78fe98,0x6f4312599e2f,0x2bec9842ba2f7,0x14dc925918eb4,0x14dc925a2634b,0x14dc91ce4d33b,0x22ac40e254c9f,0x14dc925916379,0x14dc925916fc7,0xa224812422,0xa1c47ddabd,0x10d858b4d0a,0x22ac40e6d3ed7,0x22ad60ca8cfc4,0x6f31374b4c51,0x22ad5e9c38d53,0x360381393d,0x14d0387ce145d,0x6f311d1f528b,0x9405907ea847,0x9406249a59ff,0x9406249a53e4,0x384bf116c5,0x14cf2a92e33c1,0x714bd97af2b1,0xbb3ca7b5334c,0x384c9213a9,0x6f442a24ea54,0x714d24e38c0d,0x954a6de8aaa,0x384bf5472b,0x384bf116a0,0x4fb28961237,0x3ea29bb74a,0x6f4a177ea7c1,0x7d80c0a07f70,0x6f442988346d,0x6f45c38e6369,0x14cf2a9327ac5,0x14cf2a96101cb,0x14cf44338a9c1,0x38a33286fa,0x14cf2a9326427,0x714be21a8647,0x6f442983fbad,0x714be21a94ab,0xbb3cb054d546,0x35f1fdab84,0x4e921a5b9da03,0x36049938b5,0x6f3234a2b6db,0x13354395964ae7,0x954a6e71d1a,0x954a6e7067a,0x13354395964bb1,0x36037482a6,0x360498f4ca,0x4a41778f31,0x6f45a0a916b2,0x14cf1ad71e666,0x6f45a4e5f9b6,0x14cf1ad71cfc6,0x14cf1ac33f84c,0x6f45a0a916b6,0x14cf420535d0a,0xa1bd068fc7,0x14cf42490400e,0xa1bd067927,0xa1bbc8a1ad,0x14cf420535d0e,0x38804d3a47,0x360d6bb53f,0x360c2ddfd0,0x38804d448d,0x5c6b51c00c,0x35f1feb067,0x59dd032be6,0x566e9a38cf9,0x3607ad2804,0x6f3821fc7448,0x6f31385655d1,0x6f3138563f31,0x6f3137077468,0x6f3234347db7,0x6f33ce0c25ad,0x14cf1a4c986bb,0x3604c363f4,0x14cf1a4025971,0x6f3234347dbb,0x14cf1a4c9701b,0x14cf1a37aa552,0x6f33ce0c25b1,0x3604c34d54,0x6f33ce0c265c,0x360374828b,0x6f323405ea5b,0x3603748cb4,0x9644494cdf2f,0x47e7811542,0x6f4a9a5a8782,0x6f4a9a5a93d4,0x328422207d0,0x67fe023ec2e32,0x67ff2bed699f9,0x6f31d40f4d9c,0x67fe13204426b,0x68003fd20d474,0x68003fd20ef1a,0x67fe02c4caa06,0x67fe02c4c998e,0x14fe3e21f7319,0x67fe02c4c82f0,0x67fe02c4c8f42,0x67fe02c485265,0x68003fd20d458,0x6f43125987fb,0x67fe023fd23bc,0x14fe3ead8c655,0x67ff2e1bbe6c1,0x67ff221cec101,0x67ff221cee7c6,0x67ff221caaae9,0x943b7976c30d,0x67fe0a67bc827,0x14fe3e2280589,0x3284221e2c2,0x14fe3e227eee9,0x14fe3e227ecde,0x14fe3ead8c649,0x14cf1a37aa538,0x67fe023932fc3,0x681a11d57f03f,0x681a11d57f044,0x67fe0239ff0ab,0x67ff221cecaf6,0x6f3137077e99,0x67ff221ca9651,0x6f31370349f4,0x67ff221cec0c1,0x6f3219d5db02,0x48e47e7a15,0x957eb44b6759,0x6f311cd76ef9,0x9405909c52b0,0x715dd79cffc4,0x715dd7ed48c4,0x37da87dd4c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelNA s15_T 6 s15_d_6_0 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 682 [0x874d8fa0a864d698928824deb0a80887,0xb2b184d79f3d25d690a874ddad825dfa,0x5d860db5d83b22164d04d698884d45d3,0x41d25d296886d420c10d3810d4a420c1,0xa2adeb7996d37935d79792ad841d86d3,0xbd903bd9113ad18b9311b91e37986d0c,0xa1f20c68d8b60d38bab10e8b0e20cd93,0x3d524da6d8a6de977e91cd6977e97eb0,0x5d88855dfafa8a4dfafa692a4d0adadf,0xdfb74d50dfbb5d6950d1978d01bd6d05,0xc6d32a4deb04de6de6d84dfb35d5fb15,0xd00c10d30e10dd00c094ad6dafd0960d,0x91df6d41d378d41d41d37fd41d098f6d,0x5ad79f6d82cd430c88d7934ad0e792cd,0x2724cd2a9eb96d49119093cd397fd109,0x5cd94d6ad69e9225cd691e207d807de9,0x1976cd6969b9898d8b697ad69b9694cd,0x9e92b8d0690e198ad90db8d702b5cd77,0x9b917d53bc9c920d69f98ad0f907d0e6,0x4d70d0b27d827d50270dc1d8917d53b6,0xcd69b905f698b698b4d69b98fd65dc9b,0xd00a8ad8b30c6bb8d94dc905fa30c697,0x347ad134989926b492e237d37d0aba9a,0x40c0eb9c8d1240c38cd240c11e34198d,0xd9a9c8dcb099fd49bb4929498cd4a493,0x2a9440ca99fd9b0ea9440ca96cd3adab,0xc80d4910740cf91e495b85904929a9a,0x875dfafa9cdc99cd70d5930d2170d174,0x9acd4947d4909aad4ab975dd8d1badfa,0xda9d8d0909bcda40c91d47d09bad91d8,0x494acb590492a9bcda9acd09ebc90951,0xf9490b57d8090ba4a857dc40c19047d7,0xa40cf8dd40c57d091989d40c8e8d4910,0xab9f8da967d10921da9f8da40ce8d185,0xb4d60d8b27db902437b4982a494b94a2,0xc09d60dc5d3150cab160d60d65d460d4,0x50cc5db9b94098c5d2ad8d48baad1150,0x68d9ba909d0949250c19d4909b94a492,0xa4aacd2aa9350ca919d09a9a9350c7cd,0xca977d1437da967d77d77d450c4a40b,0x7d8887d650c3b9650c650c34b9b98755,0xdb98d3d29d70d70da7dbfdc91bcad1b8,0xc3334829d5d4d29839d2935c7d9b69b7,0x9b298d7d2949d8d7dc50c349dc50cc50,0xd50cd93bd903bd9d987d30913497b490,0xecd227e9dcd22bfd7dcdc90b97d]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := decSt W_tab 527 [0x715dcefd0327,0x50e1a0cd71724,0x72b310475964,0x57d392ba576f3,0x70ce2b8ad609,0x6f4312883fcf,0x70ce2bdb5abc,0x14cf19254527e,0x6f4312aa3129,0x6f4312731a0c,0x6f43af7af306,0xb8fe9d2e7a5f,0x14cf192326b76,0x14cf1f1fa60d0,0x3651f43e09,0x14cf19203f2ce,0x14cf1921d600c,0x14cf189640ce1,0x14cdf93e1cf1e,0x6f0d29330d4c,0x6f430a05f7b6,0xb8fdf7b97f0f,0x6f433e5dda58,0xb8fe2c1161b1,0xb8ec368f2c2c,0xb901d13b05a1,0x6f32d9c2f6d2,0x6f31f6f4cb25,0x6f31f6f08e48,0x95c692a81b55,0x14ded109a2c5b,0x703e99a93932,0x6f317ccdf77a,0x14cf226568471,0x703e99a5068d,0x6f431259ac98,0x2bec9842bb160,0x6f317ccde702,0x14cf1a3a973b0,0x14d03e77cc38e,0x3603a350e9,0x6f317cce01b4,0x484776a0c7,0x14cf1a3dc2723,0x14d0387ebbe84,0x6f311d3cfcb2,0x14d037f327391,0x6f311483b1bf,0x943c4232577c,0x9c4cc2f88a72,0xb8fdfa3dbb4c,0x112fae97bfb30d,0x36eefc177e,0x70864ce26e64,0x352753779e3b9,0x6f440f57f3d1,0xa1bc4386ab,0x360ca8ba8a,0x36eefc1749,0x6f440f57f3b5,0x5ada0092c8,0x70866fb24ae7,0x14dc9cb56b627,0x7aa088f4c597,0x70865581df29,0x14cf2493bd122,0x14cf24937a097,0x14e58c030a0ce,0x75ed47de9c1b,0x75ed2dae7204,0x70866fade6ec,0x70865581ed60,0x352ab20a01bf7,0x360c29a515,0x70864ce1ff3b,0x352ab18002dd2,0x352753779769e,0x6f43125987ac,0x3527537797083,0xb8fdf76d2b2d,0x6f31f76f7f48,0x70cf171acc80,0x14cf1a3f58a28,0x6f3137825988,0x6f3219d5d0ba,0x943c76752ec7,0x14cf27d93c442,0x70f230bf7be4,0x70f230bb65cc,0x70f2168f6c40,0x6f431259a25e,0x4307d8b4eea2b,0x6f313707757e,0x20599117169f3a,0x2059a577feef04,0x6f31d41c4181,0x22ac4e84f7a6e,0x6f36bc5b0bd1,0x6f4312d89d9f,0x4307d8bcde56c,0x2059911716daed,0x2059a577ff2ab7,0x70f71051e72d,0x36dd9a5884,0x360ca8babd,0x70f2313a610b,0x208fbe3001e,0x6f3473da093b,0x6f3137825a62,0x9ae5af76a1e1,0x957ed6cbe58d,0x6f313782597c,0x957fb99d6db7,0x943c7675165d,0x3603ef6759,0xa1bbd158b1,0x14cf1a3f58a1c,0xa1c4fcd9db,0x3603ef71a3,0x6f313782637d,0x48022b0290,0x6f3219d5be30,0x48e47e5d43,0x6f3137825948,0x6f3219d5b815,0x943c76751629,0x48e47e5728,0x22ac4e84f8ae6,0x6f36bc5b1c49,0x417f77bb62,0x6f4312fa84a7,0x4307d8befcc74,0x70f230bf7ba7,0x14cf1a3d3a53c,0x7087411e8e3b,0x36dd9a5a3a,0xa1c223578103d,0x6f31d41c0607,0x6f313707b5fc,0x957ed6cf6b37,0x14dc91d4ea43f,0x14cf1a635e3ac,0xa224eaf526,0x14dc925ee8a2d,0x7aa15a614aab,0x22ac4e851687e,0x7101e686ffdc,0x22ac4e84f3ec0,0x22ac416e2b9e1,0x22c97061cff42,0x22ac6eb056a90,0x6f36bc5ad023,0x6f3137077580,0x9f98f011e5e7,0x6f31d40f4d23,0x6f31d40b26c9,0x957ebc9f098e,0x14cf27ffe7e90,0xa1bc3b0ef7,0xa1bc3b0cec,0xa1bbc8a168,0x14cf27d93c436,0xa29e9b13f5,0x14cf1a3d3ad61,0x14d043ebe1928,0x14d043eb9e483,0x14cf1a37aa4e9,0x14d0387860dd4,0xa1c481f4a8,0x75ee194b1f22,0x75ed47de9c4e,0x70f230bf7cbe,0xe731142c8b97d,0x36dd9a58a7,0x70866faddee7,0x3545a3f01d760,0x352ab20a084f4,0x70f230bf7bd8,0x3545a24d5d9c7,0x4307d8b4ed1c1,0x4396535ed96a86,0x6f4316d1b08f,0x4307d8fc6f85c,0x8fd0fa062459,0x346e4331b4eaa6,0x72b3fe420a29,0x2748287ab258e3,0x70f71051ab7f,0x70f71051a974,0x70f71044f2d2,0x70f230bf7d5c,0x794b504a307e,0x43a85c93f784b,0x2748246c8cac04,0x2749f68a5a6e91,0x36dd9a625f,0x36dd8dabbd,0x360c2ddf8b,0x70f230bf85d9,0x208fb6824ec,0x6f4312598dc8,0x4307d8b4ed595,0x36dd897718,0x70f230bb516d,0x360c29aae6,0x70f230bb5134,0x208fb63f047,0x35f1fdb368,0x70f2168f59b6,0x208e137f8c9,0x3491697b044a6e,0x4307d8b4f46ce,0x6f530de31d3d,0x349168a997c594,0x6f431259fec8,0x59dd029ddb,0x70f230bf7ba4,0x70f2168f539b,0x70f230bf7cf3,0x4307d8b4ed18d,0x4307d8b4ed204,0x4307f2e1298bf,0x208e137f2ae,0x4307d8b4ed2dc,0x442c07191bac49,0x6f3473cd5c74,0x38e05083e9,0x360c2dd5bb,0x7515c5c3b709,0x62c906c561c,0xa1c3433a2be08,0xa1c341976c06f,0x360381435b,0x6f31d4205311,0x957ed6e02f62,0x957ebcb437e4,0x6f3137077e4a,0x957ebcb431c9,0x943b798bda6f,0x957ed6cc2d9a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelNA s15_T 6 s15_d_6_1 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 565 [0xe959d59d80bd3dead70dfcdc9c922ecd,0x15f400dd20dfd0dd22dfde92ead229d2,0x9942249d99224259d26b39d4d4dd924b,0xd9efdd94d90ddd9109d9d7d3efde00c2,0x935fc9ffdffde977e925f25f3efde50c,0xdd30d7000f1e7c91ddfab900fc9fac9b,0xf9ffd2b1dde90bde9ba2dd0e9bac982,0x6922d00f8935f019fac2d0bdb0df9fad,0xad360c2dd89260c45f8922d51dd3dd69,0x6a3351bd3dd890bd698b690a245f069f,0x794dd794dd4dd790b00a296aaa89db89,0x30faa10f70aa777810f792079e922479,0xf16a37930f6a20f80d5df9f940f6ae9,0x60c60db950f60db9b93660cd940f6a32,0xd32a2bd760c10d4760c2a10db9b960f6,0xeb996a860c41d2bd4860c1bb1dd3d941,0xb0a60cf9f90b2bd9955f960c9940ba99,0x60cd955f5a40bd0e6ad94a60c55f01d7,0x79cad60cd965f3d91bd1ed95dd6a309c,0xc0a0a8bb4dd75f1970f6aaa870f77928,0x90f1eeb0a0a793475f80f592f2c883f2,0x80f2b3f2c90f00b00a90f9beb0a95f79,0x792a88b0f42a90fb9b9850fa0f7b0798,0xb0ba5f4aa95faa897981bb0f4796979,0x49b0f496a80bc0f46a6a58920d0a1baa,0x6a6a3ddcb0968b15df17dd49eb2bd6dd,0x98c5f792079196a1baa796ae60c86dd4,0x89792a43d247920d40f6a8930f58c5f1,0xd170c3bd40ba11d883bd20b0f26aaa89,0xf80f9bbc0f11dadd170c403c70a5f79d,0x90b3b403c724df1984b3bd42e9e988d5,0xbe0f170c7490d8983bd5ff9269db5dfe,0xebb5f90d270c1b2b9ddf9421d6a20d42,0xf895b520d20df03c6a0a0b2badd0b75,0xdf70aaca87df792079199943d0b0b2bd,0x98df1313c6a8df80511f6a61d313caa7,0xd55fd5f493bd4a49470c4a59049211fd,0x8dd49d0f65f6dd999d]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := decSt W_tab 527 [0x957eb40bd839,0x276d1bf990acbc,0x943b70e44e83,0x6f31370349a5,0x957eb40bd21e,0x943b70e37ac4,0x6f311cd75227,0x94059060fe62,0x276d2df7bf8707,0x94059208c60e,0x6f311cd7e418,0x957ed808c261,0x943b8146da2f,0x94059054dfdd,0x822226649549,0x82222664a19b,0x2792383a2ebb03,0xee04b59ba265a,0xee04b59ba4100,0x153f593141731,0x153f581a170d3,0xa5242d1f8a,0xee02788e5d4d6,0xee02788e5e128,0xee0276eb5aabf,0xee04b59ba263e,0x6f43125988b0,0x398600c961,0x14cf36062069c,0x72c4fd2a0386,0xbcb5cb644421,0x6f4b48d0d6c8,0x72b31047597a,0x6f48ba857803,0x70ce2b8ad61f,0x22ac417662568,0x14dc92e4aac7a,0x14dc91cd8061c,0xa224745703,0x22ac416dedb7f,0x22ac416f848bd,0x22ac3f412fc06,0x22ae7df177785,0x6f4309b9f412,0x6f4312882534,0x14cf192326b8c,0x14cf192042018,0x14cf1921d8d56,0x14cdf93e1fc68,0x6f0d29333a96,0x6f0d29dc79ca,0xb8fdf816ba65,0x6f0d5e345c6c,0xb8fe2c6e9d07,0x4a03019508a4,0x4a0301950289,0x715df2add6dc,0x715df5ce7cce,0x14cf2b2cc53ed,0x50e51c45ffa84,0x57d170eb2dff2,0x3986a1c645,0x6f44e158bd2f,0x6f44e158c981,0x72c648929ce2,0xe4fbdfdab31,0x398604f9c7,0x3986050619,0x398600c93c,0x781aee6c15b,0x3fff90b6a2,0x6f4b518e5a5d,0x6f4b518e66af,0x800746f12e94,0x6f44e0bc0748,0x6f47f1e32f29,0xd24ee6403b9e1,0x14cf360664da0,0x14cf36094d4a6,0x14cf6718d7581,0x3ad18752ba,0x14cf360663702,0x14cf360664354,0x72c505c9971c,0x7503d12215e5,0xddd5cb7fa8f44,0x6f44e0b7ce88,0x72c505c9a580,0xbcb5d403e61b,0x6f44e0d12b56,0x72c505e3024e,0xbcb5d41d42e9,0x41df6195bb,0x35f1fdabee,0x7f1821b1d807e,0x6f4dab81c608,0x6f4dab81d25a,0x112faf006f9941,0x112fd1cb8c2b4a,0x112fd1cb8c45f0,0x15514d9c54ce3,0x112fadfab7d9c6,0x112fadfab7e618,0x112fadfab3a93b,0x112fd1cb8c2b2e,0x6f4312598934,0x37da87dd73,0x715dcefd5370,0x50e1a0cd7676d,0x72b31047598b,0x70ce2b8ad630,0x14cf192326b9d,0x14cf1f1fa60f7,0x3651f43e30,0x14cf192044317,0x14cf1921db055,0x14cf189645d2a,0x14cdf93e21f67,0x6f0d29335d95,0x6f430aab3dfd,0xb8fdf85ec556,0x6f433f03209f,0xb8fe2cb6a7f8,0xb8ec37347273,0x6f44fae3b9c6,0x715f9d45da2f,0x715df2ba3f68,0x14cf2b1ebb76c,0xd2482b3885138,0x715df1cceed0,0x715df1cd361f,0x715df1c8f942,0x715dd79cffb6,0x6f431259c3c2,0x50e4ff5fdccf5,0x6f44fae3d46c,0x7eb229641489,0x715df1c8bec7,0x50e51de87c38a,0xa1bcb5f266,0x360d1b2645,0x360d1b3297,0x37da87dd3e,0x6f44fae3b9aa,0x5bc58c58bd,0x715df1ccee93,0x715df1cd2ff3,0x14dca34069c5b,0x903be9a711cb,0x715dd79cc435,0x715dd79cce4a,0x3711e5ab2d,0x14cf2b1ebb756,0x14cf2b1ebc3a8,0x14cf2b1e786cb,0x14f30424b85da,0x7eb22876c358,0x7eb22876cfaa,0x7eb20e469941,0xd2482b3842097,0xd24a6845ca28a,0x715df1c8cbf8,0x715dd79cd26c,0x50e4ff5fd9fab,0x715df1e228c6,0x715dd7b62f3a,0x50e4ff616fc79,0x715df1c8be6c,0x360c29a55f,0x715dcefce447,0x6f4309b9a853,0x50e4fed5db186,0x50e1a0cd6fa52,0x3611fd4d85,0x44be15c655e7ea,0xb8fdf76e8f06,0x6f4312598884,0x50e4ff5fef147,0x50e1a0cd6f437,0xb8fdf76d2c05,0x6f4b48d5072e,0x6f4b48d51380,0x6f47fa9851ee,0x580a92942c43c,0x27848b3df1dc1,0x72b7f88623df,0x72b31047950c,0x72b31061024a,0x6f0d293324b8,0x72b310caac37,0x72b32a77836d,0x72b32a778fbf,0x72b32a7352e2,0x7ccbf9d26f71f,0x72b310475988,0x57d1705f98cbf,0x72b3104a0f11,0x274b69095e644,0x72b312adc869,0x37ba08ff95,0x72b310475959,0x37b7a6c10c,0x72b310475951,0x37b7a6cd5e,0x37b7a29081,0x35f1fdabc2,0x3c9daeff866,0x14f6622d23f39,0x57d392b54f2eb,0x57d3922b547fb,0x57d03422e8eb9,0x14f663d02694d,0xa2ed1f00b8,0x57d155a80e8cc,0x57d154050b263,0x6f431259c3ca,0x14decff232e64,0x274d8b5f14c70,0x274d8ad51a180,0x274a2cccae83e,0x6f53423b101d,0x6f45d50109e4,0x377a387bd2df9,0x6f4312882529,0x6f4372501a83,0xd24ee63231d60,0x14cf192326b81,0x14cf1f1fa60db,0x14cf192040973,0x14cf1921d76b1,0x6f0d293323f1,0x6f43125b0c7b,0x6f43127479b9,0x6f0d29346d4c,0xddd5cb719f2c3,0x7503d0417964,0x6f430a349561,0x6f0d29addc1f,0xb8fdf7e81cba,0x86f9527f46be]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelNA s15_T 6 s15_d_6_2 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 500 [0x3c5dd6a516a1f0f17dd332d5b79bdda9,0x21f8fa0a813c6989288f5fb0d2765af0,0x5fbdf8bdfe977e9adfe98821f806ffa8,0x21b81f21971f88871ffafa851f828b8f,0xb21f50d61fc9813c2b50d713cc91916f,0xee9b0d8aa1f28670c7b9df57b31f91d7,0xdf691cd69adf85bdcdf69e9e985bd693,0x193b5bd790d7197edf696988c1f8b69d,0xdd11d6bd7193bb1f77719779d90d69d7,0x9a6d20dbdf0e69e90b69d1969e90e19c,0x46f2d1f53b698d1f53bc920d690b79d1,0x8fdfe5dfae5dfdf51922c1da1f0be989,0x1fb6d69a33c41fe1fc9833cfa0b733c8,0xb69d290dc9856f6966f69856f698b69e,0xf0a8e33c198b690a197769cddbb879dc,0xe977e9143c59b69b900d8143c77f1ff1,0xfe9896f0ee97bde986f86fe9e902f02f,0x9c9dcdc989895c98c6f78a6f7aa96fb6,0xa77c9eddfa8b43cc9fadddc98843cfa1,0x980ed27212f722728fdd30d72b43c770,0xd02fb0d4bedde922fe90bfdd2e9e9c9c,0xdc9a1f8843c2fac2d22fb0d0be6f2ec,0xd12f22db43c32f1edc98832fc9ddd2b5,0x19198922d22d5edd1ed2ed69653c6922,0x28b690a842f196980ed9b8fdd42fb0d5,0x53c20d2ed899b693b690a19776922f69,0x6d807fb0d19230d806d8999dc9520d3,0x263c522d5563cc988263cc90b807f1b8,0x8882f22d5b9363c522d58862f22d500d,0x563c580b1b17f54b3b691b1b62f56969,0x698bd5857f698e63cb70c47f691b72f5,0x5c9806d895289b2fb70ca2f1b8bd8a2f,0xd16d9bd4b8bda9d4b67f5b57f55c992f,0x99d72f90d62f3edc911d90]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := decSt W_tab 527 [0x6f433e8c7803,0x6f0d5e05bec1,0xb8fe2c3fff5c,0x6efb6883893c,0x6f431259c398,0x6f1d6a69799f,0x6f0d29add672,0x65ae7aaff38a3,0x4a0301666af9,0x57d161a6dc6ca,0x14f6622d259df,0x57ec444865b87,0x57d392b54f285,0x57d3922ec23b5,0x57d0342656a73,0x379f447b74dd1,0x586b1bd33ad09,0x57d17d7595927,0x57d155a80a140,0x57d155a80e2a0,0x14dca4e3295e8,0x57d155a80a0f6,0x57d155a80b765,0x57d155aaf3e6b,0x14f662b8fc308,0x14f662b8fd977,0x14f662bbe607d,0x14f662b8fc2d9,0x14f662b8fcf2b,0x14f662b8b924e,0x14f6622d23f1d,0x14cf19203ce6f,0x57d15405076b5,0x57d155a7c7ea5,0x57d1540508519,0x57d392b550098,0x57d155a95db73,0x57d154069e1e7,0x57d392b6e5d66,0x57d1537b096f4,0x57d3922b51273,0x6f4309b9a85b,0x57ff59ae9de4b,0x57d03422e5b3f,0x6f0d2932f127,0x57d15405076bf,0x57d392b54f280,0x57d392b54f245,0x57d03422e5524,0xb8fdf76d2b98,0x6f48ba89a869,0x6f48ba89b4bb,0x6f44cf453481,0x70ce2bb98e65,0x70cfe8768317,0x70ce2b8af0c1,0x70ce2bdb5aa9,0x6f0d2969fff7,0x70ce2c0e28dc,0x70ce45bb0012,0x70ce45bb0c64,0x70ce45b6cf87,0x3e68cbd148eca,0x70ce2b8ad62d,0x70ce2b8ae042,0x36cc1b11b5,0x70ce2c672751,0x36ccf31be3,0x70ce2b8ad5fe,0x36cc1afb17,0x36cc1b0769,0x36cc16ca8c,0x35f1fdab47,0x1e4f633750b,0x274b4e51d2169,0x274b4cb3d54e8,0x6f45d50109d4,0x6f4c5fff6d07,0x377a387bd489f,0x6f4372503529,0x14cf192328627,0x14cf1f1fa7b81,0x14cf19203e883,0x14cf19254526b,0x6f0d2969ffab,0x6f4312599621,0x6f4309f0c751,0x6f0d296a0e0f,0xb8fdf7a44eaa,0x6f431273a7bf,0x6f0d29339b52,0x40b61535d84c7,0x6f43af7acbe9,0x6f0dcef412a7,0xb8fe9d2e5342,0x6efbd971dd22,0x6f1579bcde7e,0x65ae7aaff5349,0x4a037254bedf,0x27e5147d0068e,0x274b4e51d3c25,0x14dc996fec30d,0x274b4e51d10ea,0x14ded07e0c8a2,0x14ded080f4fa8,0x14ded07e0b204,0x14ded07dc8179,0x14decff232e48,0x274b4caecd03a,0x274b4e518d82a,0x274b4caecde9e,0x274d8b5f15a1d,0x274b4c24cf079,0x274d8ad516bf8,0x27795258637d0,0x274a2cccab4c4,0x274b4caecd044,0x274d8b5f14c05,0x274a2cccaaea9,0x14cf454ab501f,0xbeacae4298ce,0x6f45dce67b0d,0xa1bd1fe668,0x360d851a45,0x360c2dd5c8,0x6f45d50109c8,0x5c9fa9a8db,0x6f43125988c8,0x6f431259faa9,0x3777fb6e95c10,0x360c2e54a8,0x14e6abe706244,0xa272fc7409,0x3777fb6e8dc75,0x3777fb6e8e8c7,0x377a387bd2ddd,0x6f4312598788,0x377a387bd2f43,0x31f96a8d3a90a1,0x377a387bda124,0x1af2fdd657d,0x377a387bd2de3,0x1af2fdce5e2,0x1af2fdcf234,0x377a387bd2e03,0x59dd02269b,0x6f0e378a8dd6,0x6f0e378a97eb,0x14cf192873743,0x35f281147c,0x14cf1928720a5,0x14cf192872cf7,0x14ce0a2394f7b,0x6f0e378a8da9,0x6f4b147d140d,0x7503b694a218,0x6f4b147d1414,0x361011b99a,0x6f46db37ebae,0x7503b694a21f,0xb8ff05c4dca8,0xb8ff05de3976,0x59e0913b11,0xbc5d0e30626f,0x4551f762ca6926,0x14cf19203cea8,0x6f43125b7369,0x6f431274e0a7,0xb8fdf76f14d5,0x2d58e485e775ec,0x14cf19203ce13,0x6f43125a40ae,0x6f431273adec,0xb8fdf76de21a,0x14cf2eefcfd9f,0x14cf2eefd09f1,0x78bba4384243,0x78bba4384e95,0x6f43125988c9,0x6f43125ac676,0x360c2f2075,0x145d06d738a090,0x145d06d738ace2,0x90a7aab48458,0x71dba8587c3f,0x71db8e2c82b3,0x6f4312599689,0x6111ac7c981d4,0x850278408584,0x71dba871d90d,0x71db8e45df81,0x6f431272f357,0x6111ac7e2dea2,0x610e4dea2dc7b,0x14cf540371614,0x76a0c4c4db8e,0xc09192ff1c29,0x14cf1adfda8c2,0xa1bd925223,0x360df78600,0x360c2dd605,0x39a030f351,0x5d8b356ed0,0x74622ead4d85,0x74622ead59d7,0xb440947e1fe87,0x7462147d2371,0x3889068d74,0x38890699c6,0x35f1fdab7e,0x578df25c27e,0x22ac4177f8633,0x22ac4177f9285,0x22ac53f7b9562,0x6f4312fa9b12,0x14cf192a4e16a,0x14cf192a4cacc,0x14cf192a4d71e,0x6f0e749bd3f2,0x6f47e929dbfa,0x6f47e929dc01,0x360e879bdd,0x6f0e749be256,0xb8ff42d622f1,0x6f0e74b53f24,0xb8ff42ef7fbf,0x4cad3de8bd08,0x14dc9141eb345,0x14cf19203ce39,0x6f431259893c,0x6f43125a8ee8,0x6f431273fc26,0x6f4309baa8fb,0x6f0d2933efb9,0xb8fdf76e3054,0x14dc9141ee84b,0x14cf19204033f,0x6f431259bcee,0x6f43125987b4,0x6f4312e12380]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelNA s15_T 6 s15_d_6_3 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 568 [0x2877f55520d8989e927f8eb11d82fb9d,0xcb57fa7f8e9c992f5bfa84ed84ed8989,0xd5edfcdc9dad8a2f698bd7bd8ab67fc9,0x3c3b8b7d192b930dd3dd9dc1dd2f895e,0xd8883cc988583c70d483c2b50dc95828,0x3cc988c83cc95b483cc98283c7bd9d50,0xfb95b988093c22d500d5b583c522d5f8,0xb691b1b093c569e2f6988d7f22d5b9c7,0xc691b293c55b883c580b1b193c54bc93,0xeadc9c1dc2dd9d8952c2dc1d5d2f2793,0xd7fc2dc911d293c90d093c90d8f2ff2f,0xf58280c529dabdabd5bfa6be9593c11d,0xcfa0afafa88f7f5fa06d269b0d69c903,0xca18f11d72890a3c72e2881a3cfa8f93,0x3cb0d80a85a3c90d30d7891a3c30d1e7,0xa3cb0d18f8920db0d5b5b0d20d0b1b2a,0xbbdc2daa3c87fca828fc2d89589520d6,0x6b28ffafa3cfac93bbbd38fc1dc2d80b,0xd33f30dba3c868ffa833f0afa0afa88,0x52f20b68f05b0d38f80ab9cbd207b3c0,0xd8b3cc1dc2d3bc1dc2dd9d2892898b3c,0x89cb3cc1dc2d8ab3c28fc2dc2d9b3cc2,0xab3c90d30d8eb3c8985d90d30ddb3c0a,0xd1e289280c3c90d30d85d8933f30d30d,0xfb0dcb3c80a22c3c11d285d89cbd2211,0x81c3c89b0d20db0d20db0d20d81b9b68,0x3f50d13f08f58f869f7ffa3c6920db0d,0x6c3c50d2b48f3b50d5c3c50de93cc1d0,0x8f2a3c5cbd0a3c33f6c3c878f50dc1d8,0xc9c3c889c00cdb3c8978943f3a3c197,0xb3cc00cbbeb3c680c8ac3c90d8930d58,0x9197a3c20d69898cc3c518f1bac3cbbf,0xc0ec3c690a198ec3c695beb230d230d1,0xd3c55d3c694d3cfa693d3c528888f780,0xe989d3c30d755d3cca87d3c7254d3c26,0x30d8ad3c698d3c5550b9d3ce97d3c589,0x2528cd3c30ddbd5db30d30d5dbd5b0d2,0xe3ce90bcd3c8e989e98ed3c2dbd5fb2,0xd3c50dc92d3c280e3c690bdd3c5b0d55,0x30df2d30d25cdf6d3c0a4d3c2e3c50d3,0xd83e3c530da80c81e3c30d30df2d56ad,0xafabd3c20d5b87d3c11ddd3c83e3c90,0xc4da4dfa19194edc4d]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := decSt W_tab 527 [0x6f430a27d055,0x6f0d29a11713,0xb8fdf7db57ae,0xa22478c942,0x22ac416e2fb8e,0x22ac416e2c654,0x88ba4c378400,0x14cf1ac3439ad,0xa1bbc8e30e,0x6f4312e12388,0x360c2e16ed,0x6f4312e123d4,0x360c2de1b3,0x360cb140a2,0x35f2854716,0x59dd89c295,0x22ac416e2d04c,0x14dc92e4ef37e,0x14dc92e7d7a84,0x14dc92e4edce0,0x14dc92e4ee932,0x22ae7e7b70b1e,0x14dc91cdc4d20,0x14dc91d0ad426,0x14dc91cdc3682,0x14dc91cdc42d4,0x22ac3fcb28f9c,0x14dc9141eb2fb,0xd24eecbd30377,0x14dc9141ebd10,0xa224789e07,0xa1c8e566f5cfc,0xa224a7250d,0x14dc9d4100956,0x14dc9141eb2cc,0xa224788769,0x14dc9141eb2c4,0xa2247893bb,0xa2247456de,0xa1b30b1dba,0x14dc9141eb2ce,0x10d74189007,0x22ac418b91f3d,0x45c0e09821ca1a,0x22ac416de978c,0x22ac3fcb29e00,0x22ae7e7b7197f,0x6f431259960c,0x22ac417d45419,0x22ac416e2c6d3,0x1e2f023af541de,0x22ac416f7f45a,0x22ac3fccbface,0x22ae7e7d0764d,0x6f431272f2da,0x22ab1fe907426,0x14cfae863068e,0x82461164e040,0x27dc290868fba1,0x7ec41df90119,0x7ec41df90d6b,0x14cf3691fa0cf,0x14cf3694e27d5,0x14cf3691f8a31,0x14cf3691f9683,0x72d6fb4bd4dd,0x88cc41b97fe1,0x88cc41b97fe8,0x6f44e97121b7,0xbcc7c98623dc,0x796f3b4eabc6,0x796f3b4eb81f,0x6f44e98a7e85,0xbcc7c99f80aa,0x6f4372501a9c,0x6f4312598887,0x6f431259f692,0x6f43127363d0,0x6f4309ba10a5,0x6f0d29335763,0xb8fdf76d97fe,0x6f43725024b1,0x6f43125991b3,0x6f4312598782,0x6f431288250b,0x6f4309ced1e0,0x6f0d2948189e,0xb8fdf7825939,0x6f43128c6c38,0x360c5c8956,0x14cf1ac340e79,0x14cf1ac340448,0x14cf1ac5e64f4,0x14d157d36e6e7,0x6f43128825c4,0x6f498be98b6f,0x6f4312882513,0x360c2debb2,0x6f431288252d,0x360c2de181,0x6f431288250f,0x360c58422d,0x35f22c48a1,0x6f431288250d,0x59dd30c420,0x14cf1ad65191e,0x14cf1ad652fc3,0x14e6ad011a64d,0x14cf1ac62957f,0x14cf1ac62a1d1,0x14cf1ac2fc781,0x14d15dcfedc41,0x6f4372501a6d,0x360c5c72b8,0x360c5c7f0a,0x3651f43dfb,0x6f4372501a67,0x5a3cf8b97a,0x14cf19203dd09,0x14cf477909ce2,0x25fb67fb1a0636,0x14cf1ac2fd5b2,0x14cf19203dc26,0x14d157d0857a5,0x6f43125995d3,0x14cf2e643b6c2,0x14cf1ac34046f,0xb8dd64547fa0f,0x14cf1ac493280,0x14cf1921d38f4,0x14d157d21b473,0x6f431272f2a1,0x14cf1ac2fc79e,0x360c29a4d7,0x14cf18963ee01,0x14d1574686980,0x6f4309b9a7ae,0x14cdf93e1b24c,0x14cdf93e1ac31,0xb8fdf76d2aeb,0x360d49c3e9,0xd24829958273d,0xa1c2223f480c2,0x6f0d91c96159,0x14cf1f1fa60f4,0x3651f43e2d,0x14cf19203cedf,0x14cf192043cea,0x14cf1921daa28,0x14cf1896456fd,0x14cdf93e2193a,0x6f0d29335768,0xd248299583152,0x6625f807fa5,0xa1bdeb4e8f,0xd24ee63231d4a,0xd24ee6323299c,0xd24ee631eecbf,0xd24ee5a65998e,0x6f0d91c96b6e,0x14cf1f1fa6b09,0x3651f44842,0x14cf19203d80b,0x14cf19203cdda,0x14cf192326b63,0x14cf189791838,0x14cdf93f6da75,0x6f0d294818a3,0x14cf192326c1c,0x14cf80b93d1c7,0x14fe3e21f89be,0x14cf19236b290,0x35f2308fc9,0xa1bbf7557e,0x1a6329b5,0x14cf192326b6b,0xa1bbc8b7da,0x14cf192326b85,0xa1bbc8ada9,0x14cf192326b67,0xa1bbf30e55,0x14cf192326b65,0xa1b339bb24,0x35f22c48a6,0xa1bdd61e2a,0xa1c8dedbf76cf,0xa1c8dedbb4644,0xa1c8de501f313,0x14cf406276378,0xa1bcf9c27f,0x14cf192369bf2,0x14cf19236a844,0x14cdffc7822fe,0x6f0d91c9612c,0x14cf406560123,0xa1bcf9d924,0x14cf4ac172da0,0x14e6abe9effef,0xa2732b11b4,0x14cf1f1fa60c5,0xa1bbf73ee0,0x14cf1f1fa60bd,0xa1bbf74b32,0xa1bbc470e2,0x14cf1f1fa60bf,0xa21301b07e,0x3651f43e00,0x14cf19203cf21,0x14cf192050cce,0xa1bbc9ec9d,0x145d7286d36cb8,0x145d7286d3790a,0x15377cb11c08c,0x14cf19203cea1,0x14cf18963f63c,0x14cdf93e1b879,0x6f0d2932f6a7,0x14cf19203dd30,0x14cf55a630fa8,0x14cf19203dcce,0x15377cb11c093,0x14cf19203dd0a,0x25fbd3aab4d25e,0x14cf19203dc25,0xa1bbc47f13,0x14cf19203dc23,0xa1b30b2be2,0x14cf19203dc2b,0x35f1fdb964,0x14eb294795948,0x14cf18963e5c4,0x14cdf93e1a801,0x6f0d2932e62f,0x14cf3834b9010,0x14eb2947965a1,0xa1bbc8add0,0xb8e41f4e2c637,0x14cf1921d38f3,0xa1bbdddbe1,0x14cf1921d38f1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelNA s15_T 6 s15_d_6_4 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 929 [0x3c08e3cae3c0a0a888898fa4d0a51f0a,0xe3c696988be3c0abbd64d97f50ec2d9e,0x2bfe3c19de3cca888fe3c19ce3c77cae,0xc0a1b1f3c1988b690a1b0f3c19691988,0xc1dc1db80cc2d6f3c691b2f3c85696f3,0xfaee3cb9ce3cabbe3c48f53fbbd230d2,0x88f3c61fd2d58fc6d0efad2d8f3cfa3c,0x8f6e3c2efa8888cf3c813f8a8f50d98f,0xf0a50afabf3c0b98f8304cfa8104cfaa,0xca2d0a33f3bcf3c8e3c55d504c5a2d71,0xacbdc8f81f88904c5a2dd6d0a588604,0xa4b604c0afab8f0a0a50e0a88e8fa2d,0xa4b704c0a2bff3c78d16f8950a0af04c,0xc4ad91f20d819f43f2b004c80a8014c0,0x4c0f3cdad504c7e80c884b804c0aae3,0x8ff80cf9bae8f28904c00704c781f3c6,0x22daa22d1bc9e9889863f63f6f3ce4df,0xc9c1d614c5b969b9b922dc959dc92569,0xf814c2b50dc959dc986f714cc92b50d8,0x4cc1d1ba14c0914cc14cc988914cc963,0xc583ce14c732f7c1dca3b50d8c970dc1,0x3cf6f324ccab7fb9888f14c70dd3d6c3,0x2f653c1950d50dc9883bf14c70debd7c,0x24c70d3b8c9b9c1d81b2b024c70db7de,0xc70d78f883c1ed5a24cc7dc1d0b0b2b1,0xc14ce9b14c19288714c2614c80b2b224,0xa1d30d30ddfdb24c30d94da1d96f894d,0xf2a1d2a1d22a6f2294d28c24c30da1d2,0xc0a62de9034ce90bc24c21ee9c9c9839,0x14c034cb0d0bd24c2b0d0ddb6fb0d134,0x124c90d024c234c30dd3d7b24c490c7e,0xfba11d2434c22020334c79b224c90d9b,0xb234c196919d14c49febdf24cf911d39,0xc4b5b924c22824c69e9724c0ae9690a0,0x734c690a190b334c691920d69f95ba24,0xa88888a34ca7f934c7be1f52dfa3c698,0x2b50d8f3cfdf80b0b69f044caa8b34ca,0x844cc9fa344cc99b734cfac98888344c,0x644c69944cb9844c00d444cc9a44cfa8,0x44c0bc958f27d8698a44c5744c2ed02d,0xf44c88888e44c0bf2fd44c50d29d65dc,0x9db4d6ed50d9f3c454cbbb90b154cb98,0xdb4d733c50d954c50d99fc9a8f13f8e,0x50d50d8a54c53f50d50d2b48f50d6ed5,0x50d52d0bc98888e54cc952dd54cc9a9f,0x8664c50de9df2f564c50d5b773c8364c,0xd864c444c00df64c89887ed50d8888,0xa64cb9888174c70d8b3ba54ccf3c074c,0xb174c70d9b3bb54cdf3c544cb9574c89,0x4c70d644c02d50d8a74c50db8fc98883,0x4ba9f744c5c1da24cfbc9fc1d84b2b27,0xd004cc980ec9b9c981b3b2b374c70dab,0xfab9184cc9fac9b9834c0b3b2b474c70,0xfa69c999f284c3dd69184c690cc9284c,0x4c888484cfa384ca33c1efa0babb44c5,0x69a9f584cf9f5c8fcbd384c104c33fa5,0xfbc44c12dfae1f364c934cd8f43f684c,0x4ce84c65dd44c88b84cfa8984cfafa5b,0xcfa8094c7bebe44cf84cfaa34cfafa66,0xebf44c8494caaa1d864cc34cc9aa8294,0x4caaa1d154cc9aa88694ca1dc9094c8b,0x4c690efa88b94ca1dc90af69fa84c899,0x34cf9fc9fe981b3b694cc99bdb254ce3,0xec90b0b3b794cc9abdb89f79fc84ce91,0xb690a6b580b3b894cc94bd84ce93b691,0xa502df64c89fa5b91a4c3b696981a4c3,0x6a4c00d5a4c990c4a4c504c890c3a4ca,0x13d89a4c604c87a4c594cd3d6a4c074c,0xd71dda4c90d8ba4c13d6900d274c02d,0xc90d881bba4ce1d500d794c374c5e1d9,0x2dc900d804caa42d90d881b4c894c474,0xc044caab94b4c904caa502dfa0bca4c4,0x8f88b4ca94cb9885b4c690cb9994cb04,0x11d8cb4c13d69b95b4c02d13d83afe]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := decSt W_tab 527 [0xa1b32488b0,0x14cf1921d38f9,0x35f2171632,0xa1b30b1db9,0x6f0d2932ee6b,0xa1aa6b3dfd,0xa1bbc470ff,0xa1aa6b3dbd,0x14cf18963ee06,0x35e95dcb3f,0x14cf19203ce0b,0x14cf19203cdd0,0x6f0d2932ea4d,0x14cdf93e1ac70,0x14cdf93e1ac35,0xa355cee6cf,0x14cdf93e1ac27,0x23f3db8960,0x14cf192062d02,0xa1bbc93984,0xa1bce49011,0x6f0d2e150f85,0x6f0faeab868e,0x35f3374405,0x73c072e8f7aa,0x383a7e7048,0x65ae7aaff388f,0x31643d98ee4,0x7503d03d48c3,0xc90c4e7e8214e,0x360efe4270,0x3d57195e50,0x6f0d29344a4d,0x6f488ee6d7f7,0xddd5cb71c100f,0xddd5cb9c43c27,0xddd5cb715c222,0xddd5c9ce9c896,0xddd8087ee4415,0x6f43125996a6,0x6f4309d752a8,0x6efb68264de6,0xb8ec36608e81,0x6f431259964e,0x6f0d29509b1c,0x65ae7aaff388d,0x4a0301092fa3,0x6f431259961c,0x6f0d2932f6b1,0xb8fdf78ad55b,0xb8fdfa41e188,0x4a0301092988,0x90dd8b3b3d9b,0x328bd30600010f,0x6f0d2952be32,0xb8fdf78cfecd,0x7503d217e0df,0xddd5cb8f05a3e,0x6f46daba9eac,0x6f538805a99c,0x6f46dab4a72e,0x76d6a54ba33a,0xc0c77385e3d5,0x6f5390befccb,0x4654c234964b56,0x6f4309d9272b,0xb8fdf78cae84,0x7503d04179f3,0x7503d04563d7,0x913756c67260,0x7503d03d572c,0x7503b6115da0,0xc90c4e7e82fb7,0x6f48dd6ef525,0x360efe4277,0x7e46676950d2,0x3d57195e57,0xddd5cb719f352,0x6f4309d8adb6,0x6f0d2951f474,0xb8fdf78c350f,0xddd5cb71c1016,0xddd5cb9c43c2e,0x360ed81e8e,0xddd5cb715d08b,0xddd5c9ce9d6ff,0xddd8087ee527e,0x6f4312599688,0x6f431259960b,0x6f0d2950988d,0xb8fdf78ad928,0x6f4309d75337,0x6f4309d7528a,0x6f4309d752a9,0x6f4309d7520d,0x6f4309d751d0,0x35e97b7561,0x6f4309d751cd,0x59d47ff0e0,0x6f43125995ff,0x6f4312599628,0xb8fdf78adb37,0x6f0d29509b46,0x6f0d29509acd,0x6f0d29509af4,0x6f0d29509af6,0x3164c971298,0x6f0d29509a99,0x23f3f939ac,0x6f43125995e1,0x6f44b51d50bf,0x6f0d2950947e,0x35f1fdb96e,0x771e9584b5ec,0xb8fdf78ad5bf,0xb8fdfa8e295a,0xb8fdf78ad520,0xb901d12181b6,0xb8fdf78ad597,0xbc5c0878b156,0xb8fdf78ad51c,0x23f3f93391,0x10e5e0fd51f8f9,0x71c9b2d63015,0x5ec2260ac531c,0x40b61545ba266,0x40b6153592d26,0x40b61392d339a,0x40b852431af19,0x6efb680466de,0xb8ec363ea779,0x6f431272f2cd,0x6f0d5d86a6df,0x65ae7aaff3885,0x4a0300e7489b,0x6f431272f2af,0x6f0d2932e639,0xb8fe2bc0e132,0x4a0300e74280,0x730cdbebf952,0xbcfdaa2639ed,0x7c976333930c,0x71c9b2ef9b4c,0x71c998c3a1c0,0x5ec2260c5be53,0x40b61545baebf,0x360d2c261b,0x40b615372985d,0x40b6139469ed1,0x40b85244b1a50,0x6f431272f374,0x6f431272f2d9,0x6f0d5d86a49f,0xb8fe2bc0e53a,0x6f433e0d5eba,0x6f433e0d5ebb,0x6f433e0d5e1f,0x6f433e0d5de2,0x361db18173,0x6f433e0d5ddf,0x5a08b5fcf2,0x6f431272f31c,0x6f431272f2f6,0xb8fe2bc0e749,0x6f0d5d86a72e,0x6f0d5d86a706,0x6f0d5d86a708,0x3164c971eea,0x6f0d5d86a6ab,0x24282f45be,0x6f431272f2ea,0x6f44b51d5d11,0x6f0d5d86a090,0x35f217163c,0x771e9584c23e,0xb8fe2d35ca56,0xb8fe2bc0e16d,0xb903ff8faa44,0xb8fe2bc0e1a9,0xbc5c08920e24,0xb8fe2bc0e12e,0x24282f3fa3,0x10e5e0fd6b55c7,0x3a83036613,0x4a0300f83c1f,0x6f53b3a018fc,0x6f53bc596c2b,0x3a82ff358f,0x6f4309b9a829,0x6f4309b9a7da,0xb8ec364f9d0c,0x6efb68155cf1,0x6efb68155ca2,0x6efb68155ccb,0x3164c92e20d,0x6efb68155c6e,0x1232bdfb81,0x6f4309b9a7f7,0x6f4309b9a7bc,0x35e95dcb49,0xb8ec364f9730,0xb8ec364f96f5,0xb8ec364f96f1,0x1232bdf566,0x3594337b63a783,0xb8fdf76e3890,0x11799ec8f21a5d,0xb8fdf76d95ef,0x10e5ab142b53a0,0x35943361337d73,0x4a0300fd8080,0x11799eaec1f04d,0x4a0300fcdddf,0x4a0300fd2e28,0x6f1de48c0618,0x4a0300fd3246,0x65ae7aaff3887,0x31643d98edc,0x6f0d2932f0c3,0x6f0d2c079284,0x6f0d2932f088,0x4a0300fc72db,0x4a0300fc7324,0x4a08d4b615e1,0x4a0300fc72e9,0x51f02b10d493,0x4a0300fc7360,0x738a8178bdef3,0x6f0d29330fa4,0x6f48e6241818,0x360f027f51,0x6f0d29330f69,0x6f4597eb930e,0x360d676e10,0x6f43125988ce,0x6f4312598808,0x6f43125a7a4c,0x6f0d2b26fa0d,0x6f43125988cf,0x6f431259882c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelNA s15_T 6 s15_d_6_5 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 543 [0xcb4ce1d5b9c94c6b4c5e1d11d71deb4c,0xd11d81c4c874cc3f7b4c11d0c4cebd1b,0xc5fa974c0e0a50b4af42dc9b909faa42,0x4c50aa74c0afafaf04c8ed8ed0afb8a4,0x9e9690a6af69fbaa4c69b74c0a8bfb9a,0xd3fb3f6afe97c4cfa8bfbba4c569a3f6,0x6920d69697bfbca4c3b694c4ce988c4c,0xd698e3f50afbda4ce958be74c0a8b69,0x84cb95bfbea4cc95e3f8cc4c0a4ce9f2,0xbc9c92b7c4cb9fa4cc9114cbbb9144c0,0x1b4cb919fec4c4e3b6969eb0b4c3b693,0x2bdb2b4c69fc4c3bc9c920d29f2bfb4b,0x20d5bdb3b4c8920d20dc9c90d4c0a86b,0x4d0a8953b69775c950a197758578e90c,0x1d8932d92db0d8e980a0c191d4c1d4c9,0xbc3c4a0c3a4c30db2d5883d4c892d4c2,0xdb30db2d886a0c6d4c730d30d5a0c30d,0x94a4c887d4c1978aa0cc00c9a0c77d4c,0x8d4c88ed4c7500ddd4c5783d88ad4c71,0xc30d94d53d1e4c82b8bd4c90ded4c30d,0xe4c0b0c2e4c8ea0c882e4c30d53d25a4,0xde98eb92d63d8e4c9a4c86e4c8a4c0b3,0xc23d691bf0d32d23dbe4cba4c89e4c63,0x90d3b8e4cf4d8990d89f4dce4c00d9e4,0x9e4c72d21d0bc0d21d72dea4cde4c42d,0xd8990d8971d00d90d90de1dda4c90d3b,0x71d88881f4c8b0c8fe4c16d71dae4c71,0x32d92db0de919c2dbe4c71d590dde4c5,0x253d24b4c2294d2057f4c896f4c21d89,0xc3afcf4c94d2afbf4c94d88f4c888f4c,0xd23daafcb4c8f3f63de9ba292d63ddf4,0xf4d8911d89f4d89b989f3f23d69f9232,0xd21df9ba21d72d5af04f42d11d2bdf4c,0x971db911d11de1deb4c11d205c5f3f72,0x71d88888405c5305c71d9af71d8911d8,0xe850a19bf4c5e4c50aaaf71d511d04f5,0x9bbdf4c8e4c89e9690acf4c7e4c19690,0x69e9e922f3f9e4c21d69e97af14ff7de,0x4c8e914f8b05cb0db0d699afae4c89e9,0x8920dc914dc91e8914dc94bc989aafbe,0xe3f8888888d05c0ae9c90a57b04fde4c,0x4c69198b690a19205c2d4c69190a515c,0x59f59f891919690a196bee]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := decSt W_tab 527 [0xc4fcf56c6b1f,0x5fb0ccb6da,0x4732b870195e98,0xb8fdfa41d370,0xb901d121739e,0x4a0300efe18f,0xb8fdfa41d335,0x59d46453aa,0x23f3ddeab0,0xbe2eef1304c3,0x5c6294320b,0x1154ca32a94b7d,0x4a0300efe154,0x59d463d826,0x23f3dd9c76,0xb8fdf7701837,0xb8fdf76e809d,0x2b6a4c4338,0xb8fdf961388a,0x59dd03195f,0x4a070657d70b,0x23f5cf9920,0x520220930c39,0xb8fdf7701a46,0xb8fdf76ecab9,0x6f3137dfbba3,0x6f32d9c2f6c4,0x6f32d9c2e655,0x274c79b647ef0,0x274c6c06f290a,0x6f31fb79f0b5,0x377926d306119,0x6f31f7cce1ad,0x6f31f6f084df,0x6f32d9c2f715,0x40b614b0dfe7d,0x40b614b0dfe82,0x6f311d27cc99,0x6f3120e1440f,0x703f59a2f0b9,0x1af278d86ae,0x6f31f6f4d98e,0x6f31f7015aaf,0x95c6acd82aa6,0x274b4dccd9b23,0x36044ca2af,0x6f31f6f499df,0x6f31f6f4b062,0x6f31f6f07385,0x95c692a80092,0x274b4dcce0415,0x6f31fb57a0b0,0x3686ba559a,0x274b4dc63a76b,0x6f31f6f504c9,0x6f31f8d820f6,0x3777fae99e63e,0x1af278defab,0x6f31f7ccba90,0x3603dededb,0x3603de74b5,0x48c27559a5,0x6f31f6f0672b,0x6f311cd747e6,0x95c692a7f438,0x3603de7e1e,0x3603748c77,0x48c19d431d,0x36037057d2,0x47e78097af,0x14ded109a1bde,0x14ded10c8a2e4,0x274c6c06f28be,0x703e7f7902b6,0x6f431259a24d,0x277952e3f8b0c,0x4801b01424,0x274c6c06fc10f,0x274c6b80645a7,0x274c6c4790819,0x703e9c208314,0x274b55f3fadf8,0x274b4e51d218b,0x6f311d27d6cc,0x3603813bb6,0x6f313b8c61b3,0x6f313707759b,0x37791ac6b414b,0x943b7976c29a,0x6f313736387b,0x6f317ccdf76c,0x6f313707746b,0x6f317ccde6fd,0x14cf1a58821a7,0x14cf48049f017,0x14cf1aba3fa99,0x14e6ac758532b,0x14cf1a3a96965,0x14cf1a3768f15,0x6f317ccdf771,0x6f311d27cc4d,0x14cf1a37aa555,0x6f311cd8c262,0x360374828e,0x65af9a0819113,0x6f311e616552,0x6f313805df8c,0x40b614ab13ebe,0x40b614aa4319c,0x6f31b9f45984,0x6f3120e16ad6,0x65ae7bc763687,0x9406360d005d,0x1179b0be74582b,0x1179b0a44448d1,0x274b4dc706000,0x14e6b389b6aa1,0x37780311821ac,0x3787b1b5ba2b7,0x1afaa0c2b19,0x274c6da9f382d,0x274b4dc63e6ec,0x14cf22656c42a,0x3e9135c998,0x6f4312dcda6f,0x2bec984aedf37,0x703e99a9125d,0x275d8d7086cca,0x274cb7466ce80,0x9db40b5562c8,0x704b2cd6b16e,0x704f552855d4,0x703fdc7ed07f,0x703fdc7217d2,0x71dba85c9e83,0x7041168e8316,0x368792766d,0x274b4dc63a7a2,0x703e8019e4ff,0x6f4312fa8496,0x14ded109a0546,0x703e99a9121d,0x274b55f4c3fa3,0x36865d1a64,0x274b4dc70601b,0x274b4dc63e8fa,0x6f313707b5d1,0x14dc99708402b,0x22ac491130038,0x14dc9a87e2217,0x14dc997073ee3,0x14dc99707557d,0x14dc99746d007,0xa224c0945c,0x14dc997073edd,0x14dc9259589e7,0x22bbf7b48c70f,0x22ac49113a2d9,0x704f5de1a903,0x22ac49111feea,0x22ac49105463d,0x22ac416e2b9d0,0x704b3590049d,0x14cf2265787bb,0x703e818ed257,0x6f43146f71ee,0x2bec9864176b6,0x703e9a8deb87,0x6f44e97543fb,0x6f313f3d69ad,0x703e99a91208,0x274b4dc707672,0x14cf226633d16,0x274b55f4c3f8e,0x36865d1a4f,0x274b4dc705fe9,0x274b4dc707461,0x274b4dc63bdbf,0x274c6da9f4eac,0x6f3137078a96,0x14cf2266353b0,0x36865d30e9,0x274b4dc9244c5,0x274c6dacdd5b2,0x14cf228cdf55d,0x14cf2297ff247,0x14cf91193879e,0x7048f5c8927f,0x14cf226633d10,0x14cf226633b05,0x14cf226568463,0x14cf1ac33f7f6,0x14e110457d3de,0x703e99a9120c,0x274b4dc9244c6,0x14cf226568464,0x274b4dc63bfcf,0x14ded07e94478,0x13167e321b1,0x14ded0828bf02,0xa1bc10ae33,0x14ded07e92def,0x14ded07e94267,0x14ded109a1bd2,0x14cf1a37abb80,0x274b4dc63bdc4,0x14cf226569d0d,0x14e6b389b8146,0x156581cf636e5,0x14ded0828d59c,0xa1bc10c4cd,0x277a71b110801,0x14ded07e94472,0x14ded07e92bfa,0x14ded10c8a2d8,0x14cf1a3a94286,0x274b4dc9244ca,0x14fe3e2678013,0x14ded0828bcf1,0x14ded07e0b226,0x14ded9375e4ee,0x274b55f3f86e0,0x14cf226582a5c,0x14cf22b6b883b,0xd24ee636b2a3d,0xa1bc10ae2d,0xa1bc10ac22,0x14cf226568488,0xa1bbc8a157,0xa2475dd41f,0x14cf226568468,0x36865061a1,0x14ded07e9360d,0x14ded109a0f78,0x274b4dc63b16a,0x14cf1a3767a81,0x274b4dc5f7cc5,0x14ded109a0543,0x14d0387860dc6,0x274c6c06f100a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelNA s15_T 6 s15_d_6_6 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 610 [0x5c4d4c695569f05c69405c3d4c196969,0x5b0f4c190e69605c5d4c20d895b5ab50,0x2f4c20d05415cf91f4c6905569215c69,0x55b5b0d6920d705c3f4c195b550e69f9,0x20d815c20d1b805c715c8920d20d615c,0x95ed15f32adb1b905ca15c8920d915c5,0x979d9dd0d792d4dd15c0999c15c7937,0x9a24f22df15ccb0c2b124f29cb0c796b,0x25c483cdb0c383c60d3db0c18025c01d,0xf8225cb7f425cdb0c60d8225c60d60d0,0x69b95625c5125c525c83b025c425c8e2,0x3c6b7943925c160d24f22d725c58725c,0x5caa4b25ceb0c7979a25c3eb0c7979b8,0x2ac25c42afb0ca25cfb0cfb0c2ac7f32,0x9c25c430c0ce83c6b792b179d25cfb0c,0xd25c41c0c1c0cf83c425c11e25c0c0c7,0x1b9493c0c49593c5e7faad7f81c0c6a8,0xcaf4c0cf25c4b94c0c992a493c0cf25c,0x25c41693c379f2dcafdb6b9d25cf2d49,0x5c61d39d6c0ca9caf64793c0ea95c0cf,0x9f2d235cdb64988135c5135c1801b182,0xc2988535c3f2f39d435c32a824f2fb24,0xc0ca9635c6a9993c29935c4835ca9535,0x2a35c29299ed38a35c47b99c15c2aa97,0x5c61d229ed61d222d35c8922d35c59ed,0xc722eb229ed8045c3bdaff35cd95a8e3,0x5c2252252245c5e35c8245c761d22145,0x69745c6919545c645c93d61d445c5844,0x3c45c3dafb45c2a45c0b8745c698845c,0x9e45c9edc45c0bb45c690aeb04da45c3,0xaf79faf7950910de45c10dfaf69f45c6,0x155c155c6b5a45c04d04b8845ce45c0e,0xc0b88355c8888355cd4d255c045c125c,0xac0c0bf4ac0c880bf22aed855c2e2155,0x5c61d455c6920558b255c855c2b55cd9,0x70dd55cabd6902b755c61d2b655c2b55,0x888265c110c8065c110c8e55cdafd55c,0x5c888883b2b8e55cb45c265c82bf110c,0x3065ceb9edebe55c4b765c4b2bf83b46,0xcdb2b0bd55cc9db265c3db165c33f65c,0xc3eb565c49d1b175c110c888882bf65,0x75cd4d875c4ac0c765c4aad7dfb2bfac,0xce45cb9b9a75c5865c375ceaf975c891,0x89085c692b3bf5a65c0e698883bf5475,0xc65c561d5580b1bc75c5675cf45cb65c,0xd88ab9bd65c61d69b90b185c69bed59b,0x51085c02d80b3bf80b0be75c5fafc961,0x385c]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := decSt W_tab 527 [0x6f311cd7c73c,0x274b4dc643f75,0x274b4dd7f9602,0x277952e3f8b08,0x703e9c2080fb,0x6f48263b226c,0x2bece980d2734,0x274b55f3b5c81,0x274b4e518d014,0x275d43d3cabfc,0x703e99a91312,0x2779525ce44ca,0x703e7f78f13a,0x274b4caecd896,0x275d42310b47e,0x274d8b5f1a01b,0x274b55f3f86ea,0x703e99a9121a,0x275d42310ae63,0x275d43d40d6a7,0x2bec9842b8e77,0x704f6f544f61,0xee02803151a0d,0x703e82dd9bc6,0x6f4315be3b5d,0x2bec987904025,0x368e8ed153,0x894a726bbcbe,0x112fae74e71efd,0x703e9cd27ff0,0x703e9cd27de5,0x6f4994a2c822,0x2bed00674ccea,0x36865ef9eb,0x7e7cc21f4d46,0x7e7cc21296a4,0x2010becf93b599,0x36865d2289,0x703e99a91c52,0x3686506be7,0x360c2ddf7a,0x703e99a91c4f,0x1556451bb62,0x703e7f78ee20,0x6f4312598db7,0x703e99a4e7ad,0x36864c3742,0x703e99a4e7d2,0x360c29aad5,0x155644d86bd,0x703e99a91238,0x703e99a91375,0x6f4312598fc6,0x2bec9842b948e,0x703e7f78f060,0x703e7f78f087,0x703e7f78f19d,0x703e7f78f089,0x3164cdf1f8b,0x703e7f78f054,0x35f1fdb357,0x703e7f78f02c,0x1554a218f3f,0x704b4fbbfe2a,0xddd5d314937e4,0x2bec9842be0b9,0x6f54139adcae,0x896de34dabd3,0xddd5cb719f2cf,0x6f431259dbc9,0x59dd027adc,0x36865061ab,0x703e99a91255,0x2bec9842b8e73,0x1554a218924,0x2bec9842b8eb2,0x274b4dc74ad25,0x274c6dab03e12,0x27795258eb3a0,0x274c6c0844694,0x274b4dc63b174,0x274c6c0844079,0x27795258eb195,0x274c6b7dbe6e9,0x6f31144422d3,0x274c6da9b0dc3,0x943b70e37ab6,0x277952e3f8b00,0x65ae7bc760fa8,0x274c6c06f1645,0x94059060fe54,0x6f311cd770fa,0x274c6c06f3526,0x274c6dbd8d127,0x274c6c2522c46,0x940590546cbf,0x6f489feb4523,0xa1be772999,0x360c2dd635,0x6f4897a45ba7,0x5f624cfaba,0x14cf1a55dc2e4,0x14d076a1146f0,0x6f34ff62851e,0x6f3137077528,0x943f5ccd4d56,0x943b7976ab33,0x13c92532178508,0x14e6ac729b5ab,0x14cf1a37aa4d6,0x6f31f6f499f6,0x6f31370774b1,0x6f313707f355,0x943b79771af9,0x15658d429f31b,0x377840ae5d96b,0x3777fae2f8944,0x14e6abe78de14,0x14cf1a37aa4c5,0x3777fae2f8948,0x14e6ac729b578,0x1af272392b1,0x14e6ac729b572,0xa27304efd9,0x14e6ac729b59a,0xa1c481f484,0x1af272392b5,0x3777faed4d18f,0x37940a7f449c4,0x284aee643f709c,0x3777fae3cb747,0x3777faed4d194,0x37940a7f449c9,0x284aee643f70a1,0x37791ac6b247b,0x6f3137077e26,0x37791ac6b1a46,0x6f31370774e9,0x6f3137d2de0b,0x377926c584071,0x13ca9e55c695dd,0x37791ac6b1b2c,0x37791ac6b99d0,0x943b79771b1f,0x1b383d9e2d8,0x13c93730465d35,0x1af27c8dafc,0x284c6787ee8171,0x943b7976a5c8,0x1af2730c0b4,0x1af27c8db01,0x284c6787ee8176,0x37791ac6b24a1,0x4801b01d39,0x37791ac6b1b64,0x37791ad368486,0x943b7976f92e,0x943b7f30e397,0x48027b7d1e,0x6f3ce755e7b2,0x6f311d5a9ca6,0x6f311d5ab329,0x94069ea7b83b,0x14cf1a67dee9d,0x14cf1a67deea2,0x14cf1a46c7287,0xb8dd63c8eda57,0x14d03880968ab,0x6f311d5aa6d9,0x9441ad3bfba2,0x96c2004aa9ba,0x943b7d05bc4c,0x9441ad3c05ed,0x943d6b3d8a58,0x96c2004ab405,0x4801b1cd5f,0x943d1cb99db1,0x6f31370a7fe3,0x943b7fbcbc72,0x943c7f2fbefc,0x2d58e47d3adb6e,0x6f31370775a4,0x14cf1a37b6a3d,0x943b7b0d7a02,0x6f3e07465968,0x6f3e0746596d,0x6f31370774b2,0x6f313708bf22,0xa8db8739bd69,0x5206925372,0x96d3f55ecd37,0x14cf1af111de3,0xa1bea5c744,0x360c2dd60b,0x3bd73f1240,0x5fc2438dbf,0x6f3139f9ca3a,0x14cf1a66cfb24,0x14cf1abca07dd,0x6f372db750de,0xa0824d7ee6dc,0x995a95ca7819,0x40b614be61f50,0x6f311cd7481d,0x995a7b9a41ab,0x40b614be61f55,0x3603748cae,0x4a7e88d57a,0x47e78108e8,0x22ac40e3776ed,0x22ac40e3776f2,0x22ac40ec63d4c,0x14cf1a63e5d6e,0x14cf1a63e5d73,0x6f311d785100,0x6f36cdc0bdd4,0x94412a601be1,0x6f36cdc0c81f,0x94412a60262c,0x9406dbce2cda,0x14dc9259589e2,0xa1c8e5677d8e7,0x14dc925c4276f,0x14e6ac729b58d,0x14dc9259589fd,0x14dc92595cb89,0x22ad5f23502e3,0xa1c8dedc7f2b3,0x14cf1a3a94263,0x14cf1a37aa4f1,0x14cf1a37ae67d,0x6f311cd77f2f,0x6f3137082aea,0x6f313703ee0d,0x6f311cd7f481,0x943b7977528e,0x6f327123df1c,0x40b614ab0c347,0x6f31378add41,0x6f311d5ee3b5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelNA s15_T 6 s15_d_6_7 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 608 [0x97975c26969589194685c0b8485c44aa,0xc22c55c72225885c69761d6976976971,0xba0ba8884bf203bf28985c69a85c7985,0x5cbed195cbc0c1bc85c70c75c782b4bf,0x1987b4bfba2e9395cbc0c1b5bf50f929,0xc61d8986b5bf5269690b6bc85c72f75c,0x5ccc0c3b3bf85c7ba795c89582b3be85,0x8a95c8dc0c252b3b095c5ba21d385c89,0x1d89561d61d1b695cbc0c575c95c185c,0x295c5895c5d95cfc0c695b95c69195c6,0x9895c32d92d0b8880b80b4bf69c95c69,0xa880a5cfaebfa0af95c5e95c568921d8,0xb0d80520d1a5c893a5c90d30d700a5cc,0xdd29592a5c411a5c6af95c60d20d3a5c,0x38f62b90baa3c79bbd2928f34a5c1115,0xb4daf48f2929b97bf24a5c297bf35a5c,0xd0c58f0b290d0c0960d60d13f34cb09c,0x9099a5c0d0c60d834f60d60d5a5c23f0,0xa10d4a10d10d26d1d0c0bfbdcbd9bdb8,0xbabd9644f6bcb098ced1d0c3b291d0c4,0x2d0c41dced292d0ca941d41d9a5c68f6,0xc79ded4b0e7943f794b796b090979798,0x994a2026d26d2008d23939797943a4d0,0xccb09fa5c9b3c7944f59cb09ced4901d,0x222fa5c8922cb3cf15c5a24f20b5cbb3,0x5c8793b22b5cd95a81b5c61d227bf61d,0xc51d79393b5c5d0c3b28795d0c22090b,0xd0c4a20908d4a2e22c3c80d01d36d3b5,0xa26d25b5c5d0c9b2226d5d0c3e24b5c7,0x80d01d01d8d0c84b5c80d8bced01d994,0xc3cd951d44fdb09cb098d0c80d01d4b2,0x51d9d0c51d4c3c51d8b5ca97b5cd95a3,0x34f7c3c5945c3c60d9d0c51d5a6b5c09,0x5ded42d9ae1d49808d00d8978f1fbdb9,0xdd1162959f2d80d492649f2d40ddc3c5,0x94a5b6b494af2d1d3c19fc3c9a27b395,0xcacb5c5bb5c69ebfa6954f529b5cf2d4,0x980550b8bfe9ba089e988bf30d70bb5c,0xcaa3901d1bcb5c60d54f60d9b5c89bf6,0x4abbfad0c994299ad0c99992fd3c5ed3,0xbf640e3cd9d9a9f2dbbfdb6201df2d49,0xcb55a7b342d4a00d10d7b3222bd0cd9b,0x3336e3c331c5c98f372d80d40d01dc0d,0xd0bbe3c32c5cae3c7910d099e3c67e3c,0x883bee3c7910]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := decSt W_tab 527 [0x943b79fe41c2,0x940590be3f9b,0x14dc925a25900,0x14dc9263ad1ff,0x22ad60c6501bc,0x22ac40e580428,0x14dc91e48ac1a,0x14dc91ce4c8f0,0x22ac40e58042c,0x14dc9f6fdd1dd,0x14dc9f6fdd1e2,0x22ac40e2970cc,0x14dc925916426,0xa1cf9b7863c82,0x14dc925c4275a,0x22c3d31d87752,0x14dc9259589cb,0x14dc92595a04e,0x14dc925916371,0x14d0387861607,0x22ad5f234d7a8,0xa225e4fd01,0xa1c8e5677d8cc,0xa1c8df678ca39,0x14dc925c42754,0xa2248119d7,0xa1c4b0924a,0x10d85be0497,0x1565885a60674,0x14dc9d4188526,0x14dc9259589d1,0x22c3d31d87756,0x14dc9268717c2,0x14dc925958a7c,0x14dc9259589f2,0x14dc925915717,0x14d03878609ad,0x22ad5f234cb4e,0xa224817889,0x14dc9259594c7,0x14dc92595943d,0xb8e425d9b1be2,0xa224810b72,0xa1c481feea,0x14dc9259593fe,0x10d858f7137,0x10d858b3c92,0x14d0387869361,0x47e780709a,0x14dc9259621fa,0x22ad5f36e5a0d,0x10d86ab55cf,0x6f3e0fffac97,0x6f3e0fffac9c,0x22ad5f24a05f6,0x14cf1a6a84f72,0x14cf1a6a8660c,0xa1bed464ef,0x14cf1a7ddab90,0x6f37a7d9dd70,0x3c37425be7,0x360c2dd60c,0xd0c8c47f9fe,0x6f32f421a3c1,0x14cf1a45f94c7,0x14cf1a5edd8bb,0x14cf1a5edd8c0,0x6f32f3f31065,0x36086361ca,0x6f36280c47f9,0x9e67a26bcc16,0x6f36280c5244,0x9e67a26bd661,0x6f31388919c3,0x6f3138893068,0x37791ac99b7df,0x6f3137361180,0x6f3137362803,0x6f3137034db3,0x943bd96d4501,0x6f3137034dd0,0x6f313a2ca36a,0x6f311cd78df8,0x6f313707c3fc,0x6f313703871f,0x6f311cd78d93,0x943b7976eba0,0x40b614ab0c332,0x6f313731decc,0x6f311d05e540,0x943b79a5434d,0x6f31144c9a4d,0x943b70ebf85a,0x940590654126,0x6f3137078a70,0x943b79a54781,0x940590653b0b,0x14cf1adcace36,0x14cf1adcae4db,0x14e6ac73684c9,0x14d03a1e4d360,0x14cf1a3a94cfd,0x14cf1a38765c7,0x14d03a1e4dd85,0x14d03a1b27e7d,0x14d03e77ca0a1,0x40b614ab0d9cc,0x6f317ccdda9a,0x943bd96d38a7,0x360419e0d1,0x40b614ab0d9d1,0x3603a329d1,0x6f3137361bab,0x4801debabe,0x6f317ccde4e2,0x48477683f5,0x6f3137361176,0x943bd96d3cdb,0x4847767dda,0x6f3137034176,0x6f3138236296,0x15b414750931b,0x15e0f9aeca933,0x14cf1a38c7ca6,0x14d03879c1407,0x6f311ced5235,0x14cf1a41ff533,0x14d04dbc5f276,0x14cf1a388c381,0x14cf1a387d8d3,0xb8dd63c9b5b78,0xb8de83aca35c3,0x14cf1a38765e4,0x360381431d,0x14cf1a38baaad,0x14d03a1c73b9a,0x6f31371879c8,0x14d03879b441c,0x14d03879b3e01,0x943b798bda2d,0x360381c475,0x14d037ef2e471,0x943b70e37a82,0x14d03878632ae,0x14d0389691b53,0x1653775821b7d,0x14cf1a69fd454,0x6f379695d4b9,0x67fe023c1cd6a,0x360581fed8,0xa1c22356b5792,0xa1c2235673138,0xa1c341976c899,0x14cf1a4fc4aad,0x6f311d0a17f3,0x6f311d0a2e76,0x9405f8e68bbe,0x14cf1a4fc6152,0x14e6ac7585323,0x14cf1a3a9426a,0x14cf1a3a958ed,0x14cf1a3767e9d,0x14d03e77ca8cb,0x6f33ce3ac358,0x6f3436eaa98c,0x3604f63e8b,0x3777fae5e26ef,0x1af2752305c,0x6f317ccde711,0x3603a31fa3,0x6f317ccde6ef,0x3603a33626,0x3603705bd6,0x6f317ccde6f1,0x4847768604,0x6f311cd78dd7,0x14cf1a37af4e6,0x14cf1a376b809,0x14d0387864f6a,0x6f311cd78d98,0x14eb29481d51e,0x14cf1a3a50fb6,0x14d0387b4a717,0x6f311d05e545,0x14d0387861606,0x14d037efb5c64,0x14cf1a3767eba,0x14d037efb5c24,0x6f31144c9a52,0x14cf1a37abb5a,0x14d0387b4ab4b,0x14d052a49d4d6,0x940590653b01,0xa1bbd21c42,0x14cf1a588219b,0xa1c68f715a,0xa1bd3516d2,0xa1bd3514c7,0xa1bbc8a1e3,0x14cf48049f00b,0xa4a1513fca,0xa1c8dedc7fad8,0xa1c8df678d443,0xa1c8df6749f9e,0xa1c8df7443630,0xa1bd5f7797,0x14d06a16acdb7,0x6f3436bc0be5,0x14cf1a6183985,0x14cf1a618398a,0x14cf1a46c4b6a,0xb8dd63c8eb33a,0x14d0387b8e3f8,0x6f311d0a2226,0xa1c54d773b,0x9405f8e6838a,0x14cf4ad7f7d03,0xa1bd5f8e3c,0x6f34380aedf9,0x14cf1a4fc614c,0x14cf1a3a943a8,0x14d06a1996b62,0x6f3436eaa990,0x14cf1a3a94281,0x14e6abe78f4b9,0x14e6ac758531f,0x14cf1a3a94270,0x3777fae5e26f3,0x14e6ac7585356,0x15658d42a09c0,0x14e6ac758531d,0xa27305067e,0x14e6ac7585345,0xa1c4b0922f,0x1af27523060,0x14cf1a618502a,0x14eb29481ebb8,0x14cf1a3a94291,0xb8dd63cbd3831,0x14cf1a3767243]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelNA s15_T 6 s15_d_6_8 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 841 [0xa8f360d60d9f3cb9332c5c53f3226f3c,0x60db8f09fbd10d34fdf3c09bf3c3360d,0x5c793c5c1e791c5c0a79004c79ff3c4b,0x8f10d91d85c5c41d0910d3c5c9b7984c,0x41d0988c5ccd0c10d30e10dcd0c7c5cc,0x97964f91d41d8c5c341d41d304c41d3,0xd33bc5c364fdd0c79eed37979d8f796b,0x509a04c56904c10d91d79cb09a964a10,0x88de4da9f8ff6d91d09e8f91dfb3b04c,0xc4aed0c80908dcc5c4aed0c4aed0c09f,0x10d26d10dec5cec5ca2d4a4aa2d4adc5,0x94a4afc5c4afd0c34a10dfd0c1e4a10d,0x994a0d5c0e0c8094a8c5c0e0c0e0c4a9,0xc5c5b4a1e0c1e0cdc5c80d1d5cdedeed,0xfc5c793f04ca93ba9a979790d5c1e0cf,0x3e0c014c2cd0ea93a64f0b093aa92e0c,0x84f7919f7974f3114c3e0ca90d5c6b09,0xd5c1e0ca94e0c791d5c090e7929f0e79,0xd5c58d5c69b96d5c0a5d5c580b4d5c84,0xd5c708d5cca69ad5ce92069190b7d5c9,0x63f4d5c7d5cbd5c20d698055bd5c90da,0x3398dd5ca95e0c9ba9cd5c29514ccd5c,0x3d14c1c14c1d9b14c7932a240b814c79,0x24c66ca8824c1724c49498524c48324c,0xfaa2a343962d13999aa1d3ed5c2dd5ca,0xe0c2a242a2a6e0c1e2f24cefd62d6a39,0x7e0c994299997e0c99eb99992a2fd5c6,0xc01d01d8e0cfd5c1e5c4a8e0c990e5c,0x9034c6a16a096ad948e0c0e5c01d128e,0x1d9d91d9d93e5c32e5c9e0cd90e5c14d,0x49f19434c19ae0cd91e5c3d9d9134c09,0xc9a01d9a2249fd5cf9cbf2280b13dbb0,0x1d0e5c249994a7b49be0c4a59db49be0,0xa949ce0c4a5b6b499ace0c80d491e5ce,0x9d6ed60d60d454c6dbf41d6a096ad9ab,0xe0c60db96e5c60db9b93de0c110ce9d3,0xcfbdb934fb54c099e5c60d86e5c8ebfd,0x4c60d60d8164c40be54c3be5ca9f1ae5,0x165cee5cee0cde5c60d60dce5cd44c56,0x60d8065c664c331f5cee0cfbf60dfe5c,0xd2f5c764cfe0ce44c60d60d3fe0c60d,0xc0942aa64c45f5cfe0c60d83f5c60d6,0xf43f5c010c465cb64c010c73ffe5c301,0xcf00c9f5c42a154c52d48f5c010c81c,0xc3b1cf40cff00c49df00cc5daf5cf0,0xc4565c7ed0f0c254c30f0c0ebba994ff,0xff5cd92bfc9fd7da4f3df5c0f0c2b7f5,0x8f5c41f0cd9f1f0c89f1f5c1f0c1ae5c,0xf5c874c8f5c8674c1cf574c2a1f0c82b,0xc6a4f29b3f60d88a74c360d974c090ba,0xd42f0c2a10db9b9e9fae5ce74c09ff5,0xc43f0c1ebf284c3d941d32a006c2f0c1,0x92a88106c42a3c5cb9b96a3f0c41d006,0x206c4aa4c5caa897981b106c47969797,0xa80b306c46a6a56a11f706c61daa0b0b,0x6c4f0c41db4f17dd1b006c6dd106c496,0xa06c6a888906cfaebfafa9e5c5706c80,0xd4cf4a808d00d7c5c2a896c5c4b06c41,0xcf830941dae5cf9f3cfeedded42d49e1,0xcce5cc96cfde5c14d5cfa915cf8341d4,0x5d0b6cf60d88216cfa8016cfafa1bbe5,0x309e84c3416c41316c1f5c3cffbf4aac,0xaf9b79a5d616c3516c2f5cf84c333eb3,0xc10d36f0c10d10d816c6f0c716c0cf0,0x41d5f5c294c41d30b0944f3098916c6f,0xb09097979b16c7f0c41d916c37f0c41d,0xf5cb16c8f0c79a16c37979394c793796,0xedf00ca94caa994caa43af5c4aa616c9,0x2cfb94c79f]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_9 : List (List Nat) := decSt W_tab 527 [0x14d03e77c9c71,0x6f317ccdda9f,0x14cf1a618502f,0x14cf1a3a94cf9,0x14eb29481ebbd,0x14cf1a3a94cdc,0x59cd2f0542a,0xa1bbd12576,0x14cf1a3a94c95,0xa1c4b09c54,0x3603a329d6,0x14cf1a376ed8d,0xa1c47e3d4c,0x360370cace,0x14cf1a3a94260,0x6f317ccddebd,0x14d03e77ca0a5,0x4847767dd0,0x14cf1a37aa59c,0x14cf1a37bf00c,0x14cf1a478e959,0x14eb294825097,0x14eb29481d30d,0x14eb29d32ac78,0x40b614aa40a84,0x14cf1a3770852,0x14d0387869fb3,0x6f311cd7dde1,0x14cf1a70e0275,0x14d03878609ac,0x14d037ee1ef1e,0x14cf1a3767260,0x14d037ee1eede,0x6f3114332d0c,0x14cf1a37aaf00,0x14d03879b3e05,0x14d052a49d4d0,0x9405904bcdbb,0x14cf1a4969380,0x6f311e10e0a4,0x6f3365580ce7,0x65af9a0817441,0x15b413e93030b,0xa8af7f6672,0x14d03879bdc72,0x6f311ced1aa0,0x14cf1a95b12af,0x6f330e1f09f2,0xa1bbd28330,0x6f311ced49f9,0x14eb29481d561,0x14eb29482509c,0xa1bbd19882,0x14eb29481dd58,0x14eb29d32b6c3,0x40b614aa414cf,0x59cd2f03dce,0x14cf1a38c38b7,0x14d03879bd018,0x6f311ced0e46,0xa1bbd2d9a6,0xb8e41f4eb3dee,0xb8e41fd9c1759,0xa1c481fee9,0x6f311cec803b,0xa1c492faa9,0xa1bbd12593,0xa1c492fa69,0x14cf1a38baab2,0x36038587eb,0x6f311cec7c1d,0x14d03879b3e2b,0xa1c54d609b,0x14d03879b3df7,0x47e7951b30,0xa1bbd1a6eb,0x6f311d7c8de1,0x6f33655c49c8,0x3604907b0e,0x65ae7bc7619bf,0x31655507014,0x47e7806e8b,0x47deed3f45,0x3603710681,0x14d037ef2de4c,0x47deecbb85,0x14cf1a4b000ca,0x6f3399b0083d,0x65ae7bc71e51a,0x316554c3b6f,0x6f311cd77902,0x9405905474c7,0x14d052a49d4da,0x498a43b213,0x14d0388bf982b,0x940815c8a8ec,0x4a3000b018,0xa1bbc8a1b1,0x65ae7bc76a7bb,0x6f0faeac943b,0x35f1feb8a8,0x1541b930ceef,0x6f311cda2058,0x3e1fbfd792,0x40b79c27810f9,0x96c219f3568f,0x6f3137077478,0x96c1ffc758f6,0x943b7976aa83,0x6f332846c699,0x943d84e624a6,0x6f3137034207,0x6f3138410cbd,0x1e2f0232491686,0x40b614ab0c22f,0x40b614ba24f3b,0x40b7349dde028,0x6f313805b887,0xb8dd6412cf5c7,0x40b614ab27fcf,0x40b614ab0c207,0x40b614a9fe025,0x40b7348db7112,0x40e4193cf1700,0x40b732eaf7994,0x40b614aa40a8e,0x40b732eaf7379,0x40b614ab15b7d,0x6f31370774a5,0x6f35addd04c0,0x6f313705334f,0x6f35add8d22e,0x6f31371879f4,0x6f313fe2c2b6,0x65ae7bc71dcd8,0x93f3c679298e,0x6f31371879d6,0x6f3114332d16,0x943b9c821a7b,0x93f3c6792373,0x11799ec0457fdf,0x943b798c4531,0x6f31370774a6,0x11799ec038d17d,0x9405bc00090f,0x6f311cd93bd2,0x65af9a0817439,0x6f311cec8258,0x9405bbff9e19,0x94096a198b9f,0x6f311ceca139,0x6f3138411720,0x360381d2de,0x6f313708d7d6,0x6f31370921f2,0x9405904e311a,0x943dff08b138,0x943dff1de5d1,0x4802e9b61d,0x9c4cdd2899c3,0x9405bbf30c84,0x48050c637e,0x47ebe2eb8e,0x59dfebff16,0x943b7c53c9af,0x940d06c0c265,0x943b7978ddce,0x940594dd7059,0x940972d2d8b3,0x943b7cec5953,0xa881bbae92f1,0x1de5116401ac07,0x1de523623d3cf4,0x6f3137077f5f,0x9405bd393d3a,0x6f3137d2e87d,0x943d1c4c1178,0x9405bd39371f,0x360bc821fc,0x6f3e18ac5169,0x98054304e708,0x23abe1809f7449,0x23abe1809b6f01,0x23abf37eca494c,0x6f3137077ff3,0x943b9e326029,0x6f3271245a85,0x40b79c27810fe,0x6f37b0933ae5,0x6f3271282c5f,0x96c21a0886f4,0x96c1ffdc8f76,0x6f3137077ec3,0x96c1ffdc895b,0x943b798bdae8,0x36038144ba,0x360655ed14,0x4804917e01,0x6f383c352477,0xa2af22748d5e,0x3606ea3fd6,0x3603748d0c,0x4f06d10ce5,0x40b614ab13f16,0x40b614aa4e6c4,0x6f3141820e98,0x65ae7bc761a1b,0x9405bd9ab571,0x1e2f023249168b,0xb8dd63c9bcebc,0x40b614ab0cc7a,0x40b614ba25986,0x40b7349ddea73,0x6f313805c2d2,0x360472d0e2,0x6f313805c2bc,0x4802ae61cf,0xb8dd6412cf5cc,0x40b614ab27fd4,0x40b614ab0cc52,0x36038143ae,0x40b614ab5108a,0x40b7348f0a177,0x40e4193cf1705,0x40b732ec4a9f9,0x40b614aa414d9,0x40b732ec4a3de,0x40b614ab15b82,0x6f313709702c,0x3605ac61ab,0x9405bbfb674f,0x3609c763e3,0x6f313f6c0f9d,0x6f313b19fe38,0x3605ac69eb,0x943b9c822092,0x6f313fe2c2e9,0x6f313fe2c2df,0x3164c9f96a1,0x6f313fe2c282]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_9 : LevelNA s15_T 6 s15_d_6_9 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 735 [0x2aa1d716cc3faa2a010c94fc94c6a62d,0xf0c816caf0caf0c2aa1d2a10da1dc16c,0xcd16cbf0cfb0e10d2ae16caf0cd16c4a,0x16c8e0c991e5c4cf9987cfbf0c32abf0,0xa2a492a1cfc4f8e0c7cf12a8e0c8e0ce,0x41d3c4fcf0c8cf42aa16ccf0ccf0c992,0x9cfdf0c7cf13df0cdf5c1af8a941d3d9,0xcd9a4f389cfef0c8cf43d3f797930e79,0xc4f41ff0c0a4c5cf6a8a96aff5cd9426,0x55b4c02d7941d094b4c001c2a4cff0c8,0x1d10d092af4a538b4caa7b4caa2a6b4c,0x541d49494aff7dcb4c0fdbb4c91d3af9,0x4caa1c4caa526c0c4caa5af14deb4c4a,0x1c10d35b10d4a10d10db95b10d10d2c,0xc5c00dcc5c2a726c8e1d826c498626c2,0x2d926c8926c49f2ddb649c16c4ab9b9d,0x8b26c498b26c001c10d30e10d001cb94,0x6c13d2ae26c301cd26c4301c2aec5cb9,0x401c10d42a10d10d401c42de26ce1dd2,0x10d4a4afbe16ce26ccbfd26c492af26c,0x501c4a4afc5cacfacff2d4a64a10df2d,0x236c49be0c0949be0c4ad4f501c34a4a,0x36c9910dbcf601c14949601c497b494a,0xdbcf701c792a49701cd4f99436c8cf2,0xd49ccff2d4a4a6994a4cff2d826ce1d8,0xe0c801cbcfa92a49801cccf636cc4f80,0xe0c4a5b80d1d5c2a49ce0c4942a494ac,0x901c2a836c4a636cce0c236c449736cc,0xda93ba97937980d901c436c49980d80d,0x4f3ba934c4c7979379a01c79acfa968e,0x41da9b01c236c4096af79379379a01cd,0x9936c7c4cc01cbcfa92b17afa99cf8d9,0x1c436c43d99c4c7979b36c3a36c8c4c7,0xe01c3ba9ccf6e3fa98d95cf09a98d9d0,0xca9636c41dc4ca9d36ccc4c6ac36c8af,0x8e36cec4cc91b936cb9690cc974f5f01,0x36c526c146cb984fc9f36c1ec9046ca9,0xca9a9011c79736c09a93ba9fc4c791ba,0xd785c0d4cab7b89111c3046c40d4ce36,0x311c566a9b4b793a5b1b836c29211c51,0x93959596f4c19af4c199f4c411c8f4c,0xddf4c511ccf4c1959bf4c1939d93d931,0x46c99346c2aaaf28d01d9af28d2f3f18,0x4a5b6b499a911c4a888546c4a04fdcf4,0xdb49911c497f4c36f305c59a1949911c,0xf949f2d746cdb60f94949911c546c491,0x5c53b5846c49a11c60f949f2d4980d60,0x22271d826c72d626c01d998946c55670,0xd7b499a10dc0d4a4a7b49f2d2a24b949,0x9240d49cbf79999b46cb46c23ddb4901,0xf949c46cc11c8090ba4a49b11c4a5904,0x40ba7b49d11cd46c10492f2dc46cdb60,0x63d9999f2decfdb60f949ecfe11cd46c,0xc993299311c999a9a72dc46c80df4d4a,0xfcf01d4b201d411cf46cb26c99fcf311,0xf7b494a49f11c4a59db49f11c9a2411c,0x9249f2d4a5b59b94af2df2d2f46c99fc,0xdb49321c9a221c9a121c49021c4a5904,0x91fd421c39999421c63d7b49321c4a59,0x1fd701c9]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_10 : List (List Nat) := decSt W_tab 527 [0x480a8b6195,0x36038587f5,0x943b9c821aa1,0x943b9c821a77,0x480a8b5b7a,0x6f313709723b,0x9c16e286e4c2,0x36079c3cc1,0x276d1bf9840065,0x9405bc00720c,0x9405bc005958,0x6f3120f2418d,0x9405bc005d76,0x65ae7bc7619b7,0x3165550700c,0x9405bbff9e0b,0x9405bbff9e3f,0x9408bb9f0bf3,0x9405bbff9e90,0x9763a170bb3f,0x6f311ceca15f,0xb7a8e192adc9,0x9405bbf30caa,0x47e7977e8f,0x47eb1ffb20,0x943b7e1d789b,0x940f23b81c5c,0x36149ae066,0x36149f1d47,0x11799ec0457dd4,0x943b70e3e586,0x11799ec0349cd8,0x93f3e963180a,0x6f3bd8e0aaa6,0x316554c3b67,0x6f31144422ad,0x93f3e962ad06,0x93f3e962ad14,0x6f3137057543,0x943b755bafde,0x9c4cdd24651e,0x943f5344659d,0x9bf2eeda037a,0x1179a4458c2398,0x3b88c7de41,0x1179b0be74581f,0x6f43125ae55b,0xb8fdfa3d9e7a,0x940593ac572c,0x1179a4457f6af0,0x3b88bb2599,0x1179b0a4443647,0x6f311cd752a0,0x35f71f5712,0x941054f9517f,0x65ae7bc760f82,0x65af9a081786d,0x6f33a2695d89,0x35f1ff08ec,0x940815c8af11,0x4a3000b63d,0x99368806d7f8,0x4a6d11fc86,0x94096a045b50,0x47e781ca6a,0x47e227210d,0x23f6abfcef,0x47e7825039,0x94059313c788,0x6f352247d1e4,0x6f3137085e79,0x6f311eba8d06,0x6f35225522d3,0x6f352247d2e5,0x6f43125acca4,0x6f3117c249ef,0x6f0d2bd07d35,0x9c4cde622882,0x40b734a193476,0x9c4cc2f86886,0x9c4cc2f86785,0x943b7b59c608,0x940972db7787,0x943d84e628da,0x943b797897d0,0x59dd036bb7,0x9bf2f25830ed,0x47e26ae902,0x520223309f17,0x23f6791c48,0x940598b05f60,0x943b797899df]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_10 : LevelNA s15_T 6 s15_d_6_10 := levelStepA_fast (nl := 998) (nx := s15_x_5) (decHints s15_P 238 [0x99621c499999521cd980d4999521cbcf,0xc149991fd621c621c23d23d49621c399,0x72d156c99156c721c4a40ba4a801c621,0x256c49821c1fdd99980d821c2a801c2a,0x67b99f2d80d4971d71d356cccfcaf72d,0xd4980df2d4980d69980df2d4949f2ddb,0x206919196979456c2079191971d80d40,0xd93d914f3ba98756c3656c79690a556c,0x890e111ca56c1956c11d9d931921c1fd,0xdc56c8b56c61d656c346c111c111c61d,0x484b756c446c61d8961d61d111c61d61,0xb09066c6b0dff56cba08961d89e56cd9,0xa9a9166cd05ca96aa9a9ba380c089a91,0x9546c109215ca9a9a21ca9256c14e05c,0xd963415ca9c21ca9ecf64315ca9b21ca,0x515c0ea9846ce21c6a921da9d21c746c,0x520d15adbf41ddbf89a9e21ca9356c64,0xcd93d9b15c0ed9366c20d956cf9266c0,0x51eba46c466c895b520d366cf21c946]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := (((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ (s15_d_6_3 ++ s15_d_6_4))) ++ ((s15_d_6_5 ++ (s15_d_6_6 ++ s15_d_6_7)) ++ (s15_d_6_8 ++ (s15_d_6_9 ++ s15_d_6_10))))
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := (LevelNA_append (LevelNA_append (LevelNA_append s15_l_6_0 s15_l_6_1) (LevelNA_append s15_l_6_2 (LevelNA_append s15_l_6_3 s15_l_6_4))) (LevelNA_append (LevelNA_append s15_l_6_5 (LevelNA_append s15_l_6_6 s15_l_6_7)) (LevelNA_append s15_l_6_8 (LevelNA_append s15_l_6_9 s15_l_6_10))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 2492 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := decSt W_tab 527 [0x761132e31796,0xe4ed1e68e0bfd5,0x50e4055199a5de0,0xe4ed1e68e0bfc7,0x6f34854cb134,0xe4ed1e68e0bfc9,0x9b099a0037e6,0xe91abdb071a067f,0x713c1c8c10425,0x713d3be4341f3,0x514e4e254621653,0xe91abda6a05749f,0x2b40a002cb6014b,0x1502bc0ee75f8,0x1502bb830e5e8,0xa34d1e0f6b,0x98d603043504b0e4,0xe91abda6a057484,0x713c1c01469a7,0x713c1c007b0fa,0x713d3be4341e7,0xe91abda6a0574f4,0x6f3137077423,0x360498ea87,0x2ad656fa430a788,0x14cf1a40240c9,0x6f323401c629,0x943c90a12436,0xe4e793a5afd861,0x4760999de7eab1f,0x70f230bf7b98,0x133c01c34762eb7,0x6f44e0b7c027,0xe96064c4de192f,0xe50b12c64dec74,0xb4c7ef54ecaeb52,0xe50b12c684c82e,0x6f4312aa0c1f,0x22ac416de892b,0x2ad65817efb1f15,0x14cf19203cdc4,0xe50b12c64dc762,0x6f4312599e0d,0x6f4312730b4b,0x6f0d2932fede,0xe50b12c64dc75c,0xb8fdf76d3f79,0x6f3139c6eda5,0x6f31f6f499c9,0xe4e65048a7caea,0xe4e61a5f67be7d,0x4780f1ce6d30533,0x2af6af349053eca,0x703e99a9120e,0x50e4051b1250cfa,0x50e655c0dc46b07,0x47609994166202d,0x2af21027ad7b4cf,0x14dc925a24058,0x14dc91ce4b048,0xa22481012f,0x476099941660140,0x22ac40e364019,0x22ac40e254c9a,0x22ad60c60dd87,0x6f3137035a14,0xe4e650485739e9,0x2ad656fa3a92e5b,0x2ad8a79e61855ff,0x2ad656f8978eb9f,0x2ad656f8978f7ed,0x14cf1a37ac79c,0x14d0387862220,0x6f311cd7604e,0x8536d48c1e1bd5b,0xe4e61a5f5f2c07,0x131266f0b71cef4,0xe4e8d6e8d82bc9,0x8536d48c1e1e04e,0x6f311d1f5286,0xe4e650489f3876,0x943b79beb093,0xe4e61a5f5f364f,0x9405907eae6c,0xe4e6504857464f,0x131266f0b71d328,0x9405907ea851,0x6f442983ed69,0x6f442a24ea4d,0x384bf54724,0x6f4a177ea7ba,0x2ad65829629b571,0x14cf2a9326420,0x6f4429881dcf,0x6f442983ed44,0x714be21a8642,0xbb3cb054c6dd,0x36049938b0,0x6f31378f5e0d,0x6f3234a2ac90,0x388171a4ec,0x954a6e70675,0x360498ec8a,0x360498ea7f,0x4a417784e6,0x476d6e4554,0x14cf1ad71cfc1,0xa1bd067922,0x360d6bacff,0x360d6baaf4,0x360c2dd585,0x38804d3a42,0x5c6b51b5c1,0x3607ad27ff,0x6f313a7072d0,0x6f3821fc69fd,0x4776279883,0xe4e6515f85c5ff,0x2ad656fa430c02b,0x2ad656fa4f7d6d5,0x6f3138563f2c,0x2ad656fa430a98b,0xe4e6515f85c603,0x2ad6570a0a777b5,0x14cf1a402596c,0x14cf1a4c97016,0x3604c34d4f,0x14cf1a40242cc,0x2ad6570a0a777b9,0x6f323405e010,0x6f31378f1a22,0x6f323405ea56,0x943c90a54863,0x3609c75b9e,0x3603748269,0x96444937aeca,0x6f4a9a5a877b,0xe4e657d0582fac,0x6f313ab003ff,0x67fe023ec3038,0x67fe02c4c82e9,0xd613e69562f6a0e,0x67ff221cec0b7,0x5145100b7ed9517,0xd613e69562f6a06,0x14fe3e227eee4,0xd613e69562f6a00,0x67fe0239fe86b,0x67fe0239fe660,0xd613e69562f6a02,0x67ff221cec0ab,0xd613e69562f6a9b,0x6f313707744e,0x3603ef6766,0x6f31d40b418c,0xe4e7938b7fac34,0x957ebc9f2451,0x715dd79cc411,0xe50b12c64dec7b,0xb4c7ef54ecaeb59,0xe50b12c684c835,0x6f4312aa0c26,0x14cf19203cdcb,0xe50b12c64dd5cb,0x6f431259ac76,0x6f43127319b4,0x6f4309b9c689,0xe50b12c64dd5c5,0xb8fdf76d4de2,0xe4e650485739eb,0xe4e7db618898fe,0x6f31f6f499d0,0x50e4051cb554794,0x2ad656f8978fc1e,0xe4e650485754f8,0xe4e65048a7d953,0xe4e6503fee8628,0x131266f0b7a6fd3,0x2af6af349053ed1,0x703e99a91215,0x50e4051cb5114ef,0x50e655c0dc47970,0x2ad656f8978eba6,0x14cf1a3a9425b,0x3603a31f94,0x2ad656f89790656,0x14cf1a37ad605,0x14cf1a3769928,0x2ad656f89790658,0x14d0387863089,0x6f311cd76eb7,0x8536d48c1e1bd62,0xe4e65040038f70,0x131266f0b8f791b,0x8536d48c1e1eeb7,0x6f313768f639,0xe4e65048bce29d,0x943b79dc5aba,0xe4e650400397aa,0x943b71230fc7,0xe4e650485754b8,0x131266f0b8f7d4f,0x1312672e4f7a2df,0x70865581df2c,0xe7a4bfef80958d,0x360ca8ba83,0x4760aee7a14b076,0x14cf2493bd11b,0x75ed47de9c14,0x70866fb2090e,0x70866fadd883,0x70865581def7,0xe7a4bfef809571,0x352ab20a00d8e,0xe4e794659cd750,0x6f313782593e,0x2ad657040b0e4b8,0x70f230bf7b9a,0xe4e793a5afb190,0xe4e793a5ab9b78,0xe4e7938b7fa1ec,0x133c01c347632d5,0x42985fee2aee528e,0x4760999de7ee8d0,0x70f230bfb949,0xe4ecfa7ddc8202,0x133c01c34f52e16,0x42985fee2aee8e41,0x36dd9a95cd,0x6f3473da4684,0x6f31d41c0418,0xe4e793a62a96b7,0x957ed74a0ed4,0xa1bbd158ac,0x360381763b,0x3603ef6758,0x6f3137825932,0x48022af845,0x4760999de7ef948,0x70f230bfc9c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelNA s15_T 7 s15_d_7_0 := levelStepA_fast (nl := 2492) (nx := s15_x_6) (decHints s15_P 3361 [0xe97a824dc95c91907a07a20e9e97e9e9,0xf3d09999aa59294b5d03630046464de9,0x39eb99799eb99990990992131c9a02a0,0xd1b1d96d9d96a66a5a43374d131c0e8b,0x93909231cd9d95a74d2b5d9d912e5a64,0x2003d84d03d6935d703d25d009115d7,0xd1a6d2b139883ad7a896dc9898845d19,0x978d184d1855d1c6d431ca4d1b6d1035,0x7934b79339339333db45d79343942933,0x136155d104d79e6dc4d335ad3929397b,0x6dbb13888d1bb1f6d42989c4dbb1da63,0xda790ebb1da3091313797b55d78dc4d8,0xd379395cd79807dc4dc4dda383cd7929,0x29a07ad731c3cd0dad3b2ad5906ad46,0x31c98dea397731c731ceb993b0b5adea,0x89931c931c333ba093b3ad294338a8d7,0x16168d391a31c113988b8d931c398d39,0x5907d395aa31cb8d1a8d2b5a31c6ad96,0x4b0be6d5a2b1cd395acab31c4297b390,0x27d1e34e05e35ab31c8ad5a6cd39b31c,0xdada1da65d339b4d1c31c19330033191,0x909ba1e3099ad1d31c1b9da805f111b9,0xa391b4dd91f99b11137de31c09ba3390,0x15d2724898c8d798cd09f31c37d1f95,0x8777a7275d5a89cd7920879c8d28cd1e,0x3d5277278d8d7777abad7aade976919,0x2d58e8d35d03d5738d57d77278acd25d,0x9c2d69196957d6938d69c2dc2d03d69c,0x819d009d69757a69c5d6969f8dc2d696,0xf219dfa29dc9245dc98a8888cad7ae98,0x877dfa39d6969b9badc9fa804dfa58e4,0x3da3d77773d2195bca8d7dfa815ffafa,0x5bcad30df8d30d796d30d24d30d7197,0xad2f3d27201901901908dcd30d73d30d,0xde9e2d0ee989e98fcd273d205b97d272,0x9205259de90bdcde905bc5de9bad8d3a,0xdb0d805ddfdb0d695b0d4ba7d6968d8e,0xcb61959db0d0becdb0d0b0d69f947d64,0x6d179657942b11909590dd81d1393e8d,0xddb6d1b21841c2b1efd79317967d11a,0x5d235f125f55d0825f1c5d09a4deb338,0x100f098800f2028ffd72691e0d6d572b,0x39eb3379319d792e3393339fad09d2dd,0x1125f177ddada63da6b09afd30bd3393,0xdafd79da3dada33dd11afd1bddadaafd,0x309dada79afd09afd7945f09fadafd87,0xd097d0195930f7920f09afdafd84ddda,0xc40fea39992b80bdeaea0e80c599a4d,0x116092bd941c40f33909ccd2e3850fe8,0x55f5a591a41c0b50f5a39d91a7d5a391,0x91190960f5a3920f109bfd1193959590,0xbd10d2a25ad2a2b60d29d1594ad47b3,0x60d45f39d142cd435a41d6a5a6a3a362,0x10d890c09b909494dd49db93cde4f309,0xd310d2b1bd10d2a10d3bf6d10d4900d,0x116a41d541d310916161865f890c10d1,0x9aa7930e79470fb41c165f41d341dd7d,0x1c795dd7933b3dd79cfd79cb4b7fd797,0x5d9b1fcdbad41c309397b396ad70fc4,0xa1e9929a27ad5a0c229a22a4a0ceadf9,0xc99993040f98d99c0d997a0c0999094,0x75f01d4901d2b50fa8d499924923df7a,0x1d01d1001d40d01d74d01d8a0c11b149,0xed98d92b2bdb8dd9d93a93798a0c3df0,0xd597b39e41cd93dfd91359dd937d21d2,0x1c175fd93d9dfd115d91612ed9616117,0x290fe92e2880f22723f2c22f2ce922f4,0x9894e8769789192f2c269a0f22295f69,0xf698a89c0f1900a5f7b0f8a891990f21,0xdd5690b5f55dfc95891985000697754d,0x3bd8b698dd69b93f2c0c5f690b27dd56,0x1c777197add0e69b99dd698403c69695,0xf7d0f709dd7b5f7a5f90d795f30d705,0x8b690a192d0f069196919c0fe94e198e,0xa0abae0f00a5ba0fe9ba80f0a89e5f0a,0xbdd0694df20d6969f985f6956969f0f0,0xf219118e3111990f151c2e3f0f6969f9,0x239492201f992e2392211151c191e301,0xb34bd3909eb33a0f333eb349251c4bd2,0x191911e0959159ab190e597e0a9351ce,0x189b0f451c0927d31119190909595900,0x1c111096df309091309451c3b9f03c11,0x1c29927e088df11451c89137dfb98945,0xa9911f26b87497df1a997999a01f2755,0x1911e31119c0f19338e59f5f49551c71,0xf651c3bd91b4dae119193311f229ab19,0x1c3ad911f5ff98b13ad91651c111f94d,0x459590019192e43e59000ca2e0651c65,0x9597a713c1e090613cb909a0d1119194,0xd09106f10931f0921f090919813c91d0,0xdf1109adf109091091b99df11b9a0de5,0x9a2726e0861f1151f91d10941fb991db,0x991f4a16f781f2004b21f4a74974a9a2,0x909191909091109091933d195e5926f4,0x7d40c6e5bca19110909191981f205910,0x40c191916f70194b31fd40c1e197a40c,0x1e09baa9f4fe2df4f8e095bda40ca1fd,0xe1b1fa9a1f670c090991fba009670c1b,0x1126f80136f51d1e1f951df9d1d951c8,0x660914446655df544091b1f51d5bd36f,0x99a9a21e0665544109cdf3b66291e409,0x929449a51cddf4949049749cdf2a499,0x51c1b09ddf0891b09eb3ba6dd31b09cb,0x9595900191911e093e59000ca2e0a9b,0x44c1f713c43613cd0d7dd13911191909,0x9097b39c1f39c5fb90939465d429c1f,0xc1db91d096b0ca2fd44129cb090912fd,0x4590d23c21f4b9b212fd09e23c09d23,0xdadaedf3bdda69d9dfedf8ddda06f43a,0x51c1dacddd51c4879d1e1adfd51c1da1,0x912fd09479d4b969d403cda405fd1f1d,0x2fdfdf146f91d2fd296892fd09879d10,0x96bd111b9d5f2fdb969d097cd1733c1,0x9833cb9118b1191d2fd090911092fd1,0xcdd4a49e51cb93b9b93112fd91d8e1f1,0x1cb94909b91b46fb9b98bb941fe51cb9,0xa94a94a94733c61fd1f30940956f49e5,0x9bbaa71ff51c0ea9f51cadd799ad351d,0x99223929a9a22239a9f51ca9a956f09a,0x4a49061c4a239049249281f061c2211f,0xf161c4a4bd161cba399fb34a99c33c4a,0xf9495a1e4966f161c4afb304addf4a91,0x9104926f261c4949f5f80d49261cf96b,0x4459590019192e43e596e0261c66f494,0xb3eb3babbaae5f361ceb3095e4111919,0x1ea9e33ca9361caaeb3c33cba04aa1be,0xb1f461ca9461cf0fd937dd9e33ca951d,0xe989190e9e90be9e9461ca9a966f13a9,0xbb197b395969e91919876f698519000b,0x4b9979999001e992561c9a09a0f1f099,0x2eb909143cb934b9b949561c0e992949,0xfb9770d88802f661cb97bdb9661c661c,0xdda0d0ddd891920a3b070d943c70d8b6,0x2fcb096f5d0843c88fdd8a88b43ca0dd,0x653c761cd0d880bf5dd0d0b6fb9761c2,0x3b645bddd4d4d943cd0d0ed1ed3b6d4d,0x806d861c889d89861c861c82ed3eb309,0x3c961cb9b90d3d6b12fb940f53c89298,0x1c961c00d89dcb089d999a24a1a2a006,0xb9b7bd3959338263c961c1a163c7b796,0x3163c2919a61ca61c199d3399d31b7d6,0xb61c29293a0962f606d29298463ca61c,0x295b61c606d6d915a3a6c7d9b02fabd9,0x4293a7b390452f29293ab61c3a0b263c,0x9c61c52fd951d3a5b9b86fabd9cac61c,0xd61c1e34e0143c4e33ac61c3a0b363c2,0xc2233b2227bd3309817fd61c73300337,0xbd9f93a27f3af917f02fa63c2982fe61,0x37f796f789f61cf982ff93a5bf972f3,0xfa6f570d8957f792f774b7e63c7247f7,0x9bdc1d5a2fb6f70d897898bd78937f67,0xcc1db2f8c91b3b47f89843cc1dc2d70d,0xa03bb2f7ddd5698aa0d8a87fc1d88773,0x1d77783d8989f1dca8888c2f8a897f20,0xf90d773c90d7b43c90d76f30d78983df,0x3d0c90890c90483c90d383c83d90d0c2,0xf11d583c83d11d05ed2712f11df1f278,0x3ce905b77fe9292fedde933de92219b7,0x883c520d5b87ffdd5890589e2fe90b38,0x83c20d020d20df957f69b0dd1df9d20d,0xd179983c573c22f469bdd0d6420d80b4,0x3c171c48a83cd0d29343a2f290ed65d0,0x353c294290bc7fb2ff5d4298c7fd4dc8,0x6677fb83cf6fb7d3a83c32fd3d99873c,0x1ed57271c6920093c2c7f87fc83cc7d,0x93c28293c61d193c061d093c72e83c00,0x1c334e7f97f2ed34b333e7f4edd7ff91,0x7f371c3342f5e34693c371c3593c3437,0xc371c33793c233371c371c3e32f83c2a,0xd1aebcb0490c42a205ed08948f2f371,0x33803f490cabd4b290b593c24a89d1a0,0x29808f471cabd33b2d2f99d302d33eb3,0xd9f9d9d53a13aab0b0963af2f06d6296,0x792944403a43a571c0b03f3a291b693c,0xa671c0bf7f3a2951d283c07fbbaa3aa9,0xf9f9dd96a583c2e90c379293429f53c3,0xd999a0c79879c6f220e99eb99063cb7f,0x97b4999f93c9a0c999930abd163c99f0,0x1daa0c6af96ad6f80d4980d03f263c4,0x1313aa0c80df93c80dd9080d40d80d49,0x93e2fd982f32dd9d99b1d91d908f463c,0xa3c51d6d962f409429771cd9f93cd9d,0x3c718f774b73a3c7e981a3cd9d9883c6,0x97a27a24e876a3c73a3ce9726a3cc95a,0xc0838f7a888bbde97a20028f77a3cc9e,0xdc9b9b95b9c938f697a3cebfac9b9fa3,0x8985000c1d775c923fb913fb958fb934,0xd789897789755cbd69033f5c934d5c9,0xb3c2197b3c7868f7871b58f728f730d9,0xbac9ab3c29b3c268f026913fe9218f28,0x9b3cba43f0bacbd0abbdbbe98aba8a89,0x5a3c58db3cf956baa3c0cb3c8abb3cba,0x3cf98ab3cf97b3c069ba3cf9b0d20df9,0x3c971c81d1e87971c44fb3c381d398fb,0x3c80a262b1c3c4c3c971c3c3c81d081c,0x298887c3c085c3c000c1d8cd71df440c,0xb4c3c6a3b3c3c297c3c2b12b2c3cbc3c,0x444e08fc3c79ec3c0098cc3c0b039094,0x93981d3c42204e9fc3c27244cc3c272,0x8e088f83d3c79ec3c2d3cf940939dc3c,0xc7446d3c20875d3c1e40ad43d3c27244,0x3c87c71c44c71c1e42b88f392e0887d3,0xcd71c879323359eb3cd3cc71cbd3c4ad,0xd3c6a0ed3c3dd3cd71c23202ad3c26d3,0xf99d3cd5df9d5d3bd9f9f98fd3cf92b8,0xb91c3caa7a3ce71cda3d5df96add3c80,0xcb94e71c4aae71c444dada34b341e3c4,0x99ea2729927e04483e3ce71caada32e3,0x1c798f99ea23987f71c2e3ceb997f71c,0xc1e3ba3c3caabbd081c3337e486e3cf7,0x5a390888e3c081c4b3398f6b394aa081,0x9d5d5a6bf94c3caa3c17f7d5d433be3c,0x9ce3cd5d8e3c5a6e3cd5dd5d83e3c6ad,0xcd5df972fd95a5ad5d86ade3cd95a6bf,0xd95a5a7e3cf9395a6ad5dd91e6bf9ba3,0xf3c7224428952028ee3c39d5dd5d9e3c,0x81f3c7922879ee3c220]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := decSt W_tab 527 [0x133c01c3517151e,0xe4e793a5afb153,0x6f31d41c05ce,0x2af21027b23fe9f,0x14dc925ee8a28,0x4760aef4b81358a,0x22ac4e84f3ebb,0x14d1a5fee957d72a,0xe4e7992b030da3,0x6f36bc5ad01e,0x4760999de7ead22,0x4760999416a1b8b,0x4762fe6e131d0c6,0x6f31d40f4d07,0xa1bc3b0ef2,0x14cf1a3d3a521,0x14cf1a3d3a316,0x2ad657040b0e4ac,0x14d043ebe0edd,0xe7a673ed78b989,0x75ee194b2128,0x7087411e8c15,0x70866fb20941,0xe7a66f0de6899d,0x3545a3f0601ba,0x70f230c1a759,0x88615218926f,0x70f71051ab7a,0x2748246c8cae0a,0x36dd9a5a1f,0x70f230bf7b90,0x36dd9a5814,0x36dd8da172,0x70f230bf7bc7,0x360c2dd540,0x70f230bf7b8e,0x208fb681aa1,0xe4e796e2824650,0xe4e793a5afb26a,0x133c6c669fb2cc5,0x6f3473da0ad6,0x6f3473cd5229,0x38e05085ef,0xa1c2235780e17,0x14cfea6c12292bbb,0xa1c3433a6e862,0x6f31d41c0df3,0x6f31d40f5751,0xe4e793a5afbb85,0x957ed6cf33a2,0x133c01c34761e3f,0x6f31d41c043b,0x3603813910,0x6f31d40b22ac,0x6f31370349c2,0xe4e793a5ab86e0,0x957ed6cafefd,0xe4e7938b7f8f62,0x957ebc9f077f,0x3603833f38,0x276d1bf990aec2,0xe4e650485805ac,0x943b79777dc9,0xe4e793a5afb150,0xe4e7938b7f8947,0xe4e650485731ed,0xe4e793a5afb184,0x6f31370773ff,0x133c01c34761a37,0x133c01c34761aae,0x133c01dd739e169,0x957ebc9f0164,0x133c01c34761a6b,0x943b7976aa0a,0x822226649542,0xee02788e5d4cf,0x6f44e0b7c044,0xe96064c4de194c,0xe50b12c64dec91,0xb4c7ef54ecaeb6f,0xe50b12c684c84b,0x22ac416de8948,0x2ad65817efb1f32,0x14cf19203cde1,0xe50b12c64e0315,0x6f431259d9c0,0x6f43127346fe,0x6f0d29333a91,0xe50b12c64e030f,0xb8fdf76d7b2c,0x715df2ad8ab1,0x57d155b613d5e,0x6f44e158bd28,0x72c899d0e5e1,0x398604f9c0,0x932e31053375,0x6f4b518e5a56,0x4aced6b11d34e0,0x2ad65834d5d884c,0x14cf3606636fb,0x6f44e0bbf0aa,0x6f44e0bbfcfc,0x6f44e0b7c01f,0x6f43125988cc,0x72c505c99717,0xbcb5d403d7b2,0x6f4dab81c601,0x112fadfab7d9bf,0x715dd79cc438,0xe50b12c64deca2,0xb4c7ef54ecaeb80,0xe50b12c684c85c,0x50e4063a6a7344b,0x14cf19203cdf2,0xe50b12c64e2614,0x6f431259fcbf,0xe50b12c64e260c,0x6f43127369fd,0x6f4309ba16d2,0xe50b12c64e260e,0xb8fdf76d9e2b,0xe96064c4de1941,0x715df1ccee30,0xe96064c4de33e7,0xe96064c5cf9ae3,0x715df2ba3f4b,0x360d1b263e,0xe96064c57f1630,0x4760bc5fc2f9582,0x14cf2b1ebb74f,0xe96fd3dafb5514,0x7eb22876c351,0xd2482b388511b,0x715df1ccee1a,0x715df1ccfa6c,0xe96064c4de1927,0x715df1c8bd8f,0x715dd79cc403,0x6f431259880f,0xe96064c4de1925,0x50e4ff5fd9142,0x6f4b48d50727,0xec1ed46c077f1e,0x72b31047596f,0x72b32a778366,0x37b7a6c105,0xb4c7ef54ecaeb64,0x57d392b54f24b,0x57d155a80a0dd,0x50e4063a6a7342f,0x274d8b5f14bd0,0xe50b13d4a5563e,0x2ad65817efb1f27,0x14cf19203cdd6,0x6f431259881e,0xe50b12c64dec70,0x6f431259c31b,0xe50b12c64dec68,0x6f4312733059,0x6f4309b9dd2e,0xe50b12c64dec6d,0x6f0d293323ec,0xb8fdf76d6487,0xb4c7ef54ecb060a,0x57d392b550cf1,0xb4c7ef54f4e3e2c,0xb4c818de4ce0240,0xb4c7ef54f6be853,0x47b177d64e3482f,0xb4c7ef5575e0e33,0xb4c7ef725e6a7b8,0x2b27353c7223869,0x14f662b8fc2d2,0xb4c7f06f5cd6ce8,0x57d155a80a0c7,0x57d155a80ad19,0xb4c7ef54ecaeb4a,0x57d155a7c703c,0xb4c7ef54ecaeb4b,0x57d15405076b0,0xb4c7ef54ecaeb48,0x57d392b54f22f,0x6f4312598817,0x6f48ba89a862,0xe838a18bf5316f,0x70ce2b8af0ba,0x70ce45bb000b,0x36cc1afb10,0x274b4e51d2162,0xe50b13d4a570e4,0x2ad65817efb39cd,0x14cf19203e87c,0xe50b12c684c82a,0x6f431259a22b,0x6f43125987b8,0x6f4312aa0c13,0x6f4309f0b8e8,0xe50b12c684c827,0x6f0d2969ffa6,0xb8fdf7a44041,0x50e42fc3caa4b0b,0x4780f1cef7fa1b4,0x50e40657dc2f083,0x2af6af351be91ee,0x14ded07e0b1fd,0x274b4e51cfa4c,0x274b4e518c9c1,0x50e4063a6a73416,0x274b4caecd035,0x50e4063a6a73413,0x274d8b5f14bb4,0x6f45d50109c7,0x360d851a40,0x3777fb6e8dc6e,0x1af2fdce5db,0x14cf19287209e,0xe50b13d4a55628,0x6f4312dcda4d,0x6f4312dce69f,0xe50b13d4a55622,0xb8ff05c4ce3f,0x6f4312598850,0x6f43125987bb,0x14cf2eefcfd98,0x78bba438423c,0x145d06d738a089,0xea632f96a9fb54,0x71dba85c9e61,0xea632f96a9fb4c,0x71dba85caab3,0x71dba8586dd6,0x71db8e2c744a,0x6f4312598820,0x6111ac7c9736b,0x6f46c08ccfbc,0x360df785fb,0x74622ead4d7e,0x3889068d6d,0x22ac4177f862c,0x2ad65817f9c1c16]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelNA s15_T 7 s15_d_7_1 := levelStepA_fast (nl := 2492) (nx := s15_x_6) (decHints s15_P 3629 [0x9ec3c293f3c81dca3c2f3c5a43df966a,0x8f181c9f3c0909886f3c181c84f3c095,0x7936b0938f7964cf3c796bf3cda4f3ca,0x9b8f4b2b10909795df3c281c0e6b09da,0xc19c8d0ff3c79fc3c5f3c6b09281c6b0,0x4c4890bbf3c79ee3c2004c06f3c0a3f3,0x9039504c793953f0a8304c0a0ac8f710,0x7b3988f3948f2959099fdff3c7988f00,0x604c390ca381ccf3c0909429fe3c381c,0x195902b2bb8fea0804c381c704c0909,0x60db9ab29481c12bd8f5aa8f799f3c59,0x1cb979b04c481c4a04cb9904c441e3c4,0xf4440bbf3c79aa79444b95c3caaa0d58,0xab29b94488f04caa09f79f8fb944aae8,0xbb9b9f8f681cb92ab8fb92e3c5b10d0e,0x2a29f681cb919f29681cb922d2ab9b98,0x797909f781c7979a04c13f6beb316b09,0x14c7963f781c7919f29781c2b11792b1,0x93a6714c6a614c0966a6014c3e3c2945,0x114c881c6a6a14e3c6a41d6ab04c23f2,0x445d3c6a881c6a829f29881c6a666a5,0xc14c2288914c4814c877981c3e40a21e,0x7789e14c2d14c79202814c790cd87922,0xaad14c787914caa77d3c71d3caa7ca89,0x9f98124cf9b14c6a8d3c0024c8af14c7,0xf14c6ae14c8043df99d3cf92d3cf96af,0x424c7922879004c722324c24892202f9,0x4c77aa0a77624c7aa456d78977287198,0x88924c7e8f981c4824c480a27501df72,0x134c7aa034c7924c741baa7278778888,0x87a24cf8f2a11d7c81cc8f2722a26e87,0x2220a20a4890288434c7334c2a234c20,0x20a20a879228734c798eb0a20a879219,0x3bb24c09f79e979e927c3c233d0cd2e9,0xae2d8a0a798a5e48888934c79234c202,0x4c79334cba04aac24c0a79aa79ba78fa,0xaa7424c77144c7480a208988e34caa93,0xc7aa7344c77ca7244caaa34c7739faa7,0x90d304c1f3caa90d79c3c790d79cd444,0xc0a20885be34caa2b1b434c787f04caa,0x6a20dd8f2f3cf9ac3c57944c48a89844,0xc20d8b44cf93b4b1b5b2b0bf24c8014c,0xa20df9d1d43df920df975d8e44c6ad44,0x12b0b044c6a3b0b59f800e43d0b524c6,0xacd3c0f9a14c6abd3c44d3b2814c792b,0x3f498749492a22d49eb999a21e0b14c6,0xbeb3bacbd9ba9a949ba929449e81c497,0x4c27244000ca2e0a9f81ca9a973f0891,0x95925988254c744154c2087091c2e450,0x26ed191c792019154c2191c79191c223,0xc0c16bf96b0ef944d1b89f6a5a44db1d,0x2754c22f9fc0c6a6ed805454cf9fc0cf,0xc299f302492234c391c219f391c23223,0x98fba0bba29991a2aba1a4b29954c391,0xc491c1a99f6b0ba73fba334c491cba4a,0xd9498a9ff94949f29f6e3c0b54c1aa54,0x59f591cf9591c497e3cf901d3bd9f93b,0xb092309834c15a9b1591cf98954c80f9,0x35e59e54c691c209202119c14c691c86,0x3754c20ab19191eb3eb311198b3c19eb,0x91c799b3c309eb337979332b111919eb,0x93925983f791c7999f2933ba979934c7,0x7920379891c8792064c1191928792323,0x4c118cb6ed1c34c63f11b9f3164c891c,0x32d69f991ce14c991cab3cd982f9b1e5,0xa979f8e3c3a4564c4991c0b4b954cf93,0x9e3c6ad9bb3c6a6a3ad96aa9664c6a6a,0xe0a91c6a3ba54cf9296a044ca91c6aa9,0x96b1e01119194459590019192e43e596,0x4cb91c4064c0cab91c4429444b91c7b3,0x9bbd9f9864c6f96a764c6511a6044d76,0xa164cf980c91cf96af955f9f96a1b11f,0x6844cbe3c693f6a744cae3ccb09c91c6,0x39296f9024c6aed3c29614c93ff96e9d,0xa44df9cb3ca63c0f9ca44d4292993f7b,0xce3c3aa64c44d44d1b5bb54c00b514c6,0xed0e3ac44c6b64c3a5ab44c9b15aa44c,0x293a5d44cd91c124c1cbfd3cd9db3c67,0x7ed16bf96224c0e3cf93ad91c3b5ba9f,0x44d764c44deb3c27f6a7edf9544d6a66,0x97a7a27a20e9e97e9e97a44d0b5bd54c,0x4c703d074c7af64ce9e97a8c9fc95c91,0x8774c7a8574cc98988274c1922003d17,0x4c03d528a3f7777ab74c7a74ce9727a8,0xe988384c2284c758db174c03d578cb07,0x2384cfab84cc92274cc98a8888684c7a,0x484cfac84c3f2c69b74cc9fa8374cfa5,0x973d19a3d7219198f84cfa8d84cfafa8,0xd30d25b684c30d7574c30dc9f30d1971,0x4c227674c2d9f221921919280af30d73,0xfe93b774c0ee989e98394c273d225b78,0xbfb874c8e9252594ce90b0afe92f9f80,0xd2b0d85f69cbf64cb0d694cb0d5b0d4,0x7a77897794c7219777594cb0d0b294cb,0xa77577726919777a94c70a70a778894c,0x697a27a69794c7a7a769b94c76977697,0x9191e719769d3f697a8c3f6969c94ce9,0x97694b78919a74ce969190a1977190e6,0xa4c8a8919c94ce9198976978919aade,0x5690ca4a4c698a893a4c192a4c71a4c7,0x589198570557894c7a57569190a19778,0x9690ca5bca7758a4c56986a4c55a4cc9,0x8a7a9a4c7994c19690a1977198a199b6,0xca4c69a0dbadba4c6969b74c19aa4c69,0xb4c0e6980b4c698ea4c69695da4c8b69,0x6a4c71a4c90d7c3f77783b4c27721972,0x71af772778719786b4c75b4c7190b4c7,0xe1982af78b4c7191b4c77a4c72a4c11d,0x5b4c19691969193a4ce9191933d690a3,0x71976919bb4c0a1e190eb219690a191b,0x9a3f0a89cb4c0e8b690a197719696977,0xa0a1b6b4c190a7bd3f0ae2dd8db94ce,0x20d6969d1d47da94c69b3f6950e694af,0xee90be9e94af69691b7b4c19694a4c,0xc69e919198eb4c6985198a890be98919,0x8ed891920a3b070d2c4c2a3c770d80c4,0x7e970c4c87c4c8a884c4ca0d8eda0d89,0xd8979b1c4c70d898af7e3f774b79c4c,0xa8fc4ce90a7ec4c78ed5694b79b2c4c7,0xdc978983dc9f1d78989f1d88881d4c8,0x6d4c83d90d891d4c90d74c4c90deb4c3,0xf278983df1d11df1d78989f1d7d4c90d,0xd8d4c83d11d892d4c11d11d76af11d5a,0xce9893d4c18fe92b7afe9e92199d4c11,0xb0d5b520dbb7c4c589589ad4ce90b6d4,0xc920d80b7d4c20d8920d5a3c20d8af69,0x1df88888888dd4c7537fcd4c80abd4c7,0x777e4cc9277dd4ce92e76e4c547f75c9,0xe9227bd4c79c4ce97a729e4c7c98e4c7,0x4c2be4c7ae4cc9e97a27a226e4c2e63c,0x4c7a80f4c275c9794c788de4ce97a2ce,0x4cc95f4cb9a0dc94f4ced4c994c1982f,0x4cc934d0ec95c9c92f4c69ae4cc9fa6f,0x857057757c9c97e4c1dfc9af4cc9887f,0xa7fd4c7755df4c698bf4c5c934d5c989,0x7780a89779afc9f3f77c9197a720ca7c,0x205c78aaf7772b7f4c7be4c730d1e789,0xc7772b8f4c7ce4c721e4c11d77787897,0xe3f28605c190a1920a2190a505c78305,0x883b1baaf7f3f699f4c233d92f2e4ce9,0xade4cc9e98ae2d3e4c0a8ac98ac94bc9,0xc19720ca897b05cc92b1b04f7c9df4c0,0xc9905c777c974e4cc977d05c5f1d7c05,0x94c588fb9af5ab7b5e4c5f05c4b7e05c,0xb205c7694b9e4cb0df9d1d57f20d8afa,0x519895003dacd690a1903de74c1b83b1,0xc695515c1dfcd4c5690a19198315c698,0x9cc4c5b15c698915c558715c5615ccd4,0xd5c95197ac9269c15c070dc967f770dc,0x225c5c9125c69e9f025cc9c988d15ca0,0x25ca0dc956956988425c5c9325c69bcd,0x7615cab225cd25c5c25cc9b25c698887,0xc5fd4c335c5235c5556978caf77f25c7,0x7835c7715c735c425c635c5535c69435,0x235ced4cc9589edc15c2daf8978935c7,0xc698b735cbb335c5e25c6958e35cfd4c,0x9519282d82d582d5545c5698345c5245,0x845c698645c55835c5f25c0e4c5558a8,0xd945c7a45c5b2d945c31d7725c5531d5,0x5cb2d645c5345c79b2b915c90d315c30,0x5c275b2d31de45c31d7925c5531d88b4,0xb2d745c5eb435c71e4cab2ba15c11d41,0x935c69caf2e4cabf15c69e921988f45c,0xc93e4cc989355c895691b2bb45c69569,0x2b845c53b2b135c0ae98555c8a455c4b,0x692beaf555e4cbb025c55694e53b0b2b,0xc7708bd57da55c7570bf87855c55755c,0x6970be9f55c892789e55c778c55c7b55,0x465c235c7771946d1bf7a8165c69065c,0xb9a0d0bf765c335c5e25c6978ac98a88,0x57788888a65cc98ed965c69fa1bf865c,0x57788075c77790da65c730d777577569,0x1969788375c77711db65c72435c77787,0x3fe9c65c233dc55c69caf21969192692,0xb94c4bc9975cc9894bc9881b1b075c7f,0x582b0b1b175c70ae9bae2dd55c2b135c,0x9d1d69bed82d8e75c5ebd65c582dc75c,0x920ca574b1b0b1b275c79af20d69b0df,0xc3b1b875c777e65c7635c7731d7c9891,0x6919019895003d1903d19e8d1903d084,0x55c34d5385c9bd573c5690a19198185c,0x85c69785c5685c5585c5b9485c69695a,0x9985c070dc9bbb9c9a2f770dc9dc4c58,0x184c5bfc9c988a85ca0d0c95197ac926,0x195cb95b98f85c6967d855c5c9e85c69,0x5cc9695c696bfb98395ca0dc95695698,0x95c05a95c695995cc1d569577895c579,0xdb2fc95d95cc1dc2dc2d985c2c95c89b,0x80a5c69f95c5b9696950bfa0d5e95c9b,0x31d7395c77b2d5531dca3a5c5692a5c5,0xc7773cf8d8b2b685c90d185c30d75b2d,0x519282d5ca82d885a5cb2d4a5c06b995,0x5c692b4a5c055f9873c69b55c0558a89,0x785c11d285c277b2d08d00008d05059a,0x9c55c33d6969219881bfbdb2d0bb8b2b,0x5691b26d695a5c06969277f8bc85c69e,0xce2d95d0b5cc1d8afa5c4bc98c989089,0x50551b0b1b1b7bf0a95cbac5d0ae9d55,0xc69ded534f087f699b5bf55695d1d550,0x8adb0b25b5c046d4b5c7a3b5c0e981b5,0xb5cb9ddd7b5c69fa4b5c6b5c5b9735c0,0xb5c730d995c7557757bb5cb989b5cb98,0x2e99b5c692935c219788cb5c78790d8,0xcbaa35c4bc91c5cba890c928abf2cb5c,0x54f582d3c5c0ba1babfba8bf00ae9a95,0xbff99bf0f920d69b0df982d5c5c5f98b,0x8977a197a7270ca779ed7897727f90bb,0x8a892ca727a27c5c4b77a776c5c7578a,0xa8978c5c78a897a7a27a8977a22b95c2,0x35c8a7a8cc5c8a89bc5c77a264f2eed8,0xa7a27a088fc5c2d95c8a7a7ec5ce55cd,0x84d5ca0d74fa0d89874f8a89197a7a27,0xa8927a288d5c8a8a897a7a286d5c8a7a,0x5c287b84f8a897a7a27a7a8928ad5c28,0xa1e5cfaeed8a6c5c8a8fd5c8a897a2ed,0x8a8dbf19fa0afa874f8a5882e5cfadb8,0x5c90d30d730dae5c0a9e5c89198ebffa,0xd90d30d730d88ce5c30dbe5c7193fdcd,0xd30d3fd89dbf30d90d30d7b4d5c30d30,0xb5d5c2211d264f271e20192fe5c90d30,0xc5c80a589fbf11d223fd896e5c211d27,0x5cb0d20d81f5cb0d5b0debfb0d6d5c5c,0x920d6920db0df9b0d20db0ddc5cb0d7c,0x9193f5c51a1c8919220db0db0d8fe5c8,0xa1c0190cae97f5ce9e985f5ce90cf0ee,0x4fe9e98af5ce99f5ce9269e9198f5c51,0x697ac97a698e9c923b3b699f5c690cf9,0xa891988e92b5c05f55c753b0e698df5c,0x6c19206c19106c58e9e98ff5c8e97a57,0x4d75f5c1971919690a198406c6919030,0x54d193b0bdf5c90d30d7af5c606c7195,0xd271cfb06c01954d02cf19019888706c,0xbe90be91e198883cf54d193b0ba4f11,0xae9e92e9892690be93b706c190be969,0x19019719016ce9e93b806c190ae90ae9,0x5c50e69e9193b906c1969e90be91920e,0x7269016c693ba06c1920d696994f697f,0x228216c77a77116c757891920ca757e9,0x16c28416c5757e97a57a272252e92ca7,0xe92e97e9c9e9916c5816ce9716c77a26,0x9e97a8a16ca0d5c957a197a7a27a7a20,0x7a57a7a2252e922065c5c9e97a2c16ce,0x955c4f58cfe97a27cf28d16ca0dc957a,0xfac95fb416c695426c589cfe95526956,2]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := decSt W_tab 527 [0x14cf192a4cac5,0xe50b1411b69c71,0x6f4312fa8474,0x6f4312fa90c6,0x6f0e749bd3ed,0xb8ff42d61488,0x47609ab1cbc2f50,0x6f43125987e1,0x47609ab1cbc6456,0x6f431259bce7,0x22ac416e2fb87,0x360c2e16e6,0x2af210283845150,0x14dc92e4edcd9,0x14dc91cdc367b,0xa224788762,0x47609ab1cbc2ed7,0x22ac416e2b9ae,0x47609ab1cbc2ecf,0x22ac416e2c600,0x22ac416de8923,0x22ac3fcb28f97,0x22ae7e7b70b16,0x6f43125987a3,0x8246116910c4,0x7ec41df90112,0x14cf3691f8a2a,0xe50edc98669d5c,0x6f44e97543d9,0xe50edc98669d54,0x6f44e975502b,0x6f44e971134e,0xbcc7c9861573,0x2ad65817efb1f40,0x6f4312598797,0x2ad65817efb2955,0x6f43125991ac,0x14cf1ac340e72,0x360c2debab,0x2ad65817f2ded3c,0x14cf1ac629578,0x360c5c72b1,0x2ad65817efb1f11,0x14cf1ac33f7d4,0x2ad65817efb1f09,0x14cf1ac340426,0x2ad65817efb1f0d,0x14cf1ac2fc749,0x14cf19203cdbd,0x2ad65817efb1f0b,0x14d157d08493c,0x6f431259876a,0x14cf19203cdef,0xd24ee63231d43,0x14cf19203d804,0xa1bbc8b7d3,0xa1c8dedbf76c8,0x14cf192369beb,0xa1bbf73ed9,0x145d7286d36cb1,0x14cf19203cdc0,0xa1bbc8a135,0x14cf19203cdb8,0xa1bbc8ad87,0x14cf19203cdbc,0xa1bbc470aa,0x14cf19203cdba,0xa1b30b1d79,0x14cf19203cdc2,0x35f1fdaafb,0xe512dc42665d55,0x6f46dab8c949,0xf0e2d9b6c8a937,0x7503d0417947,0x6f431259880d,0x1c8ab1dcee6a83c8,0xddd5cb719f2a6,0xe50b12c64dbf22,0x6f4309b9afe4,0xe50b12c64dbf23,0x6f0d2932f6a2,0xe50b12c64dbf20,0xb8fdf76d373d,0x6f43125996d8,0x6f46dab8c950,0x6f43125996b1,0x7503d041794e,0x6f4312599676,0xddd5cb719f2ad,0x6f43125995cd,0x360c29b2eb,0x6f43125995ce,0x35f1fdb95f,0x6f43125995cb,0x59dd0234de,0x6f4503a13d5f,0x71c9b2da6099,0x40b61535d5daa,0x6f4309b99f6c,0xe50b12c64daeab,0x6f0d2932e62a,0xe50b12c64daea8,0xb8fdf76d26c5,0x6f4503a149b8,0x71c9b2da6cf2,0x40b61535d6a03,0x6f431272f29b,0x360c430fb9,0x6f431272f29c,0x35f217162d,0x6f431272f299,0x59dd1b91ac,0x6f431259883d,0x6f431259881f,0x6f43125987a2,0x6f0d2932ee66,0xb8fdf76d2f01,0x6f4309b9a881,0x6f4309b9a863,0x6f4309b9a882,0x6f4309b9a7e6,0x6f4309b9a7a9,0x35e95dcb3a,0x6f4309b9a7a6,0x59d46246b9,0x6f43125987e5,0x6f4312598796,0x6f43125987bf,0xe50b12c64db8f3,0xb8fdf76d3110,0x6f0d2932f0f5,0x6f0d2932f0a6,0x6f0d2932f0cd,0x6f0d2932f0cf,0x3164c971291,0x6f0d2932f072,0x23f3db8f85,0xe50b12c64db317,0x6f43125987b3,0x6f43125ae766,0xe50b12c64db2dc,0x6f4312598778,0x6f44b51d50b8,0xe50b12c64db2d8,0x6f0d2932ea57,0x35f1fdab05,0x771e9584b5e5,0xb8fdf76d2b34,0xb8fdfa41d31f,0xb8fdf76d2af9,0xb901d121734d,0xb8fdf76d2b70,0xbc5c0878a2ed,0xb8fdf76d2af5,0x23f3db896a,0x10e5e0fd51ea90,0xe4e655f0875093,0x6f3139c6efa8,0x50e66e74125cd18,0xe4e7db7c90c91d,0x6f3137df9494,0xe4e7db7bb8cf59,0xe4e7db618898f0,0xe4e65048574aab,0xe4e7db61888881,0x274c79a8c5e1d,0x6f31f7ccba9e,0xe4e7db618898eb,0x6f31f6f4c0da,0xe4e7db61889941,0x6f311cd764b8,0x50e40528b4eff1b,0x6f31f6f4d989,0xe4e7db7bb8a83c,0x6f31f701526f,0x6f31f7015064,0x95c6acd8205b,0x6f31f6f499c3,0x274b4dccd9b18,0x6f31f6f504c4,0x3603deded6,0x6f31f6f499bd,0x3603de75de,0x3603de73d3,0x360374822c,0x48c19d38d2,0x2af6b054740cfbc,0x14ded109a0539,0x703e99a91210,0x50e4051b1251118,0x274c6da9f385d,0x274c6da9b2245,0x50e655c0dc46f28,0x274c6c06f28b9,0x50e4051cdcc9176,0x274b55f4c3f96,0x50e4051cb554786,0x274b4dc63ce37,0x6f3137079b0e,0x6f313b8c61ae,0x37791ac6b1a3c,0xe4e65048daa994,0x2ad656fa3d7a915,0x6f313736116c,0x2ad656fa3a93279,0x2ad656f8978fc10,0xe4e65048574a5f,0x2ad656f8978eba1,0x14d0c82c7e9c5cb1,0x14cf1a3a94256,0x2ad656f8978fc0b,0x14cf1a37acbba,0x2ad656f8978fc15,0x6f311cd7646c,0xe4e6504857e2ab,0x6f3137083326,0xe4e6504857e2b0,0x6f311cd7fcbd,0x8536d48c1e1bd5d,0xe4e8d6e8d808d8,0xe4e6503fee5f0b,0xe4e61a5f67a5c9,0x131266f0b7a48b6,0x8536d48c1e1e46c,0x40b614ab0c33a,0xe4e8d6e8d82fe7,0x6f313753c5d4,0xe4e65048a7b23b,0x6f311d27cc48,0x943b79c72a55,0xe4e6503fee6748,0x6f31146e8155,0xe4e65048574a8b,0x131266f0b7a5301,0x6f3120e143c7,0xe4e61a5f67b045,0xe4e61a5f67b06c,0x65ae7bc760f78,0x94059087282e,0x725055b53749eda]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelNA s15_T 7 s15_d_7_2 := levelStepA_fast (nl := 2492) (nx := s15_x_6) (decHints s15_P 4115 [0x58726cfa569626c69b9569516c5116c5,0x7194fdd16cc3f730d2a26c519926c569,0xba16c30d30d95f730d30dc26c30db26c,0x201928d26c30d30d4fd53b9cf30d30d2,0x24fd53b326c222bb16c221af616c2722,0x9d3f816ce9216c0ee98ae989e98f26c2,0x558585d4fe9e90bd26c5426ce9a0fbbe,0xe26c5b0d3bc16c5569f9569916c5316c,0x1946d5c989192236c03d197ad4f6950b,0xa03da36c1909d7a888888bcf165c0f4c,0x36c3b5c69ca3c0a19c2d46d0c989190c,0x46c698b691909d1903d284c19888888b,0xa19c2dca03d03d19690a198346c190a2,0x9190a84d69546c0a19c2d265c691f4c0,0xcffcf69d46c0ac46c1988888ecf0a196,0x8f0a19d2f4c0a384c197a698a0a7a7be,0x8256c7a8a7a0a0a89156c20a0a1fd0a3,0xc4b5c6977d69bcf1bf69484c456c0e0a,0x8756c6974f656c569556c69746c69b36,0x87dfa8a56c0a236c0a584cfa956c0e69,0xa84f066c0af56cfa88c56c0a6ba36c0a,0x84c197191988666c0a566c0a888166c0,0x6ccada66c7966c19b3d166c846c7ccf6,0x3d19406c90d9b3b256c9cf30d74b5bc3,0x19b3d366c0e36c97d1901919888b66cb,0x356c326c27636c784c176c0076c0f66c,0x19736c3e19888276cb3d19b4f11dab3b,0x5bb66c190be9566c690a19c46c19f36c,0x46c0a046cccd0a836cf9f80e0a19690a,0x20e69520a676c0a5bc66c19426ce90ad,0xc196920d69fcf69146ca7d69936c984c,0xc2190a0e1900191971969676c695bd66,0x690a195be66c19666c698b6919bfda84,0x976c78a876c7775776c7891920ca5897,0x9198a76c8569e919895890e9e90be9e9,0x556988d76c8b695c76cb95776c5690be,0xd790d286c78966d790d186c8989086c,0x9486c90d90d386c66d89e76c90da76c3,0x11db76c2711d686c08966d011d586c08,0x876ce9219886c11d11d786c66d89f76c,0x5f95976c2e569e9e92b386c9b69e92e9,0x9192986c70d0ec98a5b5692b486c9b69,0xd1e5cfa3c465cc94f4c8a534dc9125c8,0xcca70d096cc9c94edc98a88888a86c70,0xc9b9c1d7dd29d3b034dc9f85c01925f4,0xc9ec4ca0d88888196c70d2e5c5b5c9bd,0x9c9896cc9796c1fdc93e5cc94edc970d,0xcb84cca70d70dc9c96cc988996cc76cc,0x5cc9c1d8d96c565ce35c6f4cc9c1d9a4,0xd70dc1df46c526cc9cbfc1d943c9bd09,0xfa8ac98a796c8885a6cc988888f96c70,0x96cc997fc9986cc9fc4c9a6cc9156cc9,0xa6cc988ba6cd76ce9aa6cc982896cc90,0xc2a7fe9222bff35cc90d4ce97a7a2c9e,0x21b6c28fa6c12dc9e97a7a27a7a22e95,0x7b86c7f4c1d4cc97c98a89882b6ce97a,0xb196c58fc2f7b6c785b6c8900debf96c,0xc90d406c3bba6c30d256cdf5cdbf75b6,0x6cb95edc90c98a898888b6c00da0de76,0xf4c2d4ceb6c0db6c0cb6cb98900d2039,0x6c11db4f3bca6c2356ca4f6e5c7c86c8,0x69fa3a6c2193b3b69888fb6c00da0df7,0xfd86c9f4c3d4c283c6c190afa691928b,0x4b5b8b6ca0d69e927b5b496c13fd2ff3,0x596cc9e86c50e8a89569c98ac98ac988,0xb3b5b9b6ca0d0a2b6cc9e90aba5a6cc9,0xc891ad58a899c6c0a5bb6a6c8958ac91,0xbff99b4b696c23fd9d9aff86caf4c4d4,0x7c90b0b3b5bab6ca0d694bea6cb0d69e,0x283cc95d4c4bc95c9bc6c19c9200c9c9,0x93b5bbb6ca0dc9086cc9456cc98e5cc9,0x6cdc6c70dc9cc6c765c8ed569faac6cc,0x7d6cc9cc6c045cba4c88888888ec6ca5,0x699d6cc9fac9b56cb9a0dc9a0d8d6cc9,0x39dddd569fa7d6ca0d70dc9c9888ad6c,0xd88888888ed6cc56cc9b96b5cf95c8dd,0xd6cc970d865c145cca4cc84ca0d70d70,0xcc9888ae6c6b556c626c9e6cf95c8db8,0xfac9e56cc9b9dc6c6f6cc98888888ee6,0xcfabf6cfab9c989f6cb98f6c697f6ceb,0xfa58abed6c3bdfaebfaec6cda4cfacf6,0x8ff6cfafa8df6c3b697b656cfafa874f,0xa5c307cfac98fc6c965c245c8107cfa,0x8a07cfa88888407cfac98ab8fd6c7b5c,0x7c3b698b69017c69f07c3b698d07cc98,0xd84cc98317c569fa5500d693b6969811,0xd607c166cee6c6b2d6ca65c345c0b4c,0xa5c9dd15f88888817c500d00d88517c0,0xd8b8bdf6c9b756c726c7bcb1e6c8b5c1,0x27c569b955b988888e17c00d00da0d00,0xd807c366cb93e6cb92a5cb949dc9b94,0xa27cb9927cb9827cb9500d00d88527c0,0xab0df826c6b3d6cb65c445c1b4ce84c8,0xfa6988888c27c00d00da0db97b9bef6c,0xb692f6c69fa69fa3b6969237c50ab969,0x9fa69fa69337c69cbe17c69fa566c698,0xb5c696b4d6cc65c69fa537c6969437c6,0x88637c696b4b8b517ca0d694bdb4e6c9,0xc6954f6c54f5d65c58a8a55695a37c58,0xc6ce37c5695d37c58b37c69cb027cb07,0xb3beb5e6c69d7d6b5d6c69f84c8a1ad9,0x7cc987b637c697b3b9b617ca0d569bb3,0x6d6c8a8ac9347c69c9c9247cb9c9c914,0x7cc9d07cc9007c766cc96f6cc96e6cc9,0x8a888747cc98547cc9447cc96b5bcb22,0x6cbb5c3a5caddcfdf65c545c2b4c094c,0x93b1b3b0b8b2bab717ca0dc9db956c92,0xa38d1938d19690a192191973d73d771,0xd83d776b690a1919a3da3d6985198919,0x9192ae5c4bc9897a45cc9897c93b4c83,0x7c8550ca75c47c8ac9b47cf1df1dc95c,0xb2d7731d5f47c69772e57e47cc9589d4,0x57c25157c57945c57945c4b4c057cb2d,0xc21982d88357c31d31dc989317c197a2,0x919f0d30d757c2195b4c30d192197657,0x517c075cb45caaf6d4c357c69b47ce91,0xbc904f90dc989897a57c8978857cf0d7,0xaf3bf47c0ae98989c0dc57c90db57c4,0x57c7e57c573b857cc0d7175cc45c6b4c,0x40d88067c5085c617c275ceaf557c55f,0xd7205c7d4c7b4c294cc47c20d69b0d55,0x7c30d730d777467c7367c7772b957c40,0xc73d78767c30d719a3d8567c30d72781,0x17ca66ca67c606c90d966cde5c73d967,0x7f67c7e67c7778c67c657cb67ca3d199,0xcaaf1d177c90d077c78975b6c790d789,0x6c30dee5c83d377c83d7277c90d7767,0x777ca57c8577cf1df1d7b6c477c6b6c6,0x7a17c7c77c7277c578a77c778877c1e7,0xd087cb2d7c77c7867c31d31d88d77c75,0xc31d31d7b6c90db17ca66c8187c30db2,0xd30d787c30d90d7687c30d7e57c88387,0xcb66c30d706c30dd0f30db67c30d19f0,0xc30dc87c30db87c30d88887cf0d19e17,0xc68f383c4b6b3b077c19f0df0d30dd87,0xd33df0de0df0df17c8b6c386ccb5c5a5,0xd397c90d30d7297c90d7888e87cf0df0,0x6c90d806c90d43f90d677c90d89c0d90,0xc90d797c90d697c90d84be87cc0d899b,0xcd4be77c5b567c89c0dc0d997c90d897,0xde2dc0de0dc0dc66cd26c8bf7bfe0fd,0xd8d97c30d7c97c645c789b5b887cc0dc,0xcd66ce26c9bf34f4bf77c540d8f97c90,0x888888885b8b097c40d58027cab6c486,0xc7b3c483cbddecd4b2b5b667c540d40d,0xb6b987c40d40dd1d40de0d40da06cfe5,0x9190a3d6985198919219005beb2195b1,0xa7c0f1dc95c91922c900c9ca897690a1,0x7c197aca7c208d0008dca57ba7c8ac9a,0xa7c219191e21982d88da7c031dc98942,0xc89080b7cf0d0527c226d2583cda7c2a,0x9ba4b7cba3b7c89baba11dc9898902b7,0xb0b7cc0d0bacedbafcdea7cba0ae9898,0x7c5f9627cf9dedfa7c557b7c06b7c503,0xf9b7ff9eadba7cf969f955f99b7cf98b,0x76c2b06c2f66c2727001902b1b7c40d0,0xb06c22783d700aa08ab7c22a3d0827c1,0x31d0bb2b7c8db7cf1d0eb6ccb7ccb6c,0xc31d0eb6c11d927c176c80c7c27b2d70,0xc22219226c7c211d25c7c206b7c882c7,0x9c7c2287c7cf0d19c27c276c23cf28b4,0xd4c2c7c2db7c219f0df0d2bc7c2ac7c2,0xd33d202d27cfb6c786c375cf45c305c8,0x11d1d7c11d270d7c11d0888cc7cf0df0,0x90c6c11d4cf11d405c11deb7cba89c0d,0xd7c11d4d7c11d3d7c11dba4bcc7cc0d8,0x394c3c7cbaab7cba89c0dc0d6d7c11d5,0xdc0de2dba0c0d376cf26c475cfaf2af,0xcd7c11d8ad7c279d7cfbd088b4b7c7cc,0x6c886c476cacf575c155c4c7cf9540d8,0xd8888888ed7cf97bec7c40d58e27c1c,0x505c9d4c3af494cfb7cf9bb7cf9540d4,0x194b1b5b8c7c40d40dd1d8040d6cffbf,0x7c657c1969197a19690a191969190a0e,0xc0691920e1921921905bca19690a195c,0x7a19196e7c0a1e19019719690a192687,0xe989e950a196c7c787c19237c50a1919,0x887c190ae90ae90ae9e90ae90ae90a0e,0x69b0db0d69f969b0d1e695697e7c7c7c,0x69190a197e7c8c7c987c1969b0d69b0d,0x690a9c7c757c191969690a7a197a7a19,0x9690a2b87c1919692192192219219219,0x7cc87c191969197a0e1969192198e7c1,0x9197a7aae7c0a19192199e7c1969e9ac,0x7c219690abc7cd87c1919437c690a7a1,0x95c6ce99b3ce9805c1ee9692ce7ce9be,0xf7ce9fe7ce9ee7ce9e9de7ccc7ce87c8,0xfb44f675c255ce90ae90ae90a1f7ce90,0x982f7cdc7c0b7cf87c857ce2de933de9,0xf69775c1e696f7ce96925f7c694f7c21,0xc69692f7cec7c097c5637c696c6c69bb,0xd69b0d69b0d696989f7c698f7c697f7,0x97c957cd1d6933d69ab3ce2f14fad4cb,0xcc980abf7c57c91924bde7cfc7c1b7c1,0x8acf7c8abe7c0d7ca57cf1dc98ac9355,0x2b7c297c0c98aba4bc9df7c509b192cb,0x397c5580aa0da0d5850575ef7c8ace7c,0x5b50b8c6c20d5b5c9894bc958a691d7c,0x20db05c20d69b0df9ef7c20dcf7cff7c,0xcc90ae9de7c2d7c497c89016c20dbb3c,0xc3d7cb57c8ac9555c0a8ac98a8a89008,0x8ac98a898a208cc90ae9e2d8a108cee7,0xae90ae90ae9308cfe7c3b7c697c8ac9,0x9508cc9408ce94d7c797c20ee94bc9c9,0x9608c0f7c5d7c897c5c90a8a80ae9bac,0x9898afb0b5c0ae9898a8a975c655c0ae,0x8c1f7ce96d7c4b7c997cc57c89e90ae,0x8c0ae9ba88908c89c3dc9b37c8a8987,0xc5676cd4ffb1b5ca75c755c8708c20d6,0xc88888d08c20d047cc08c2f7c7d7ca97,0xf59d4af594c20d408c20d308c20d108,0xbdb8d7c5b7cb97cd57cd1d21de2d21df,0xdc989518c19418c2c37c5318c55fd69a,0x4f7c9d7ce57c31d937c4c5cbed5697be,0x697572e58a895197a250ca55782d908c,0xc19718c2ca82dd37c5618c5f9695a08c,0x7c6b7cc97c0a37cf95e75c0f9c989818,0x890e190a0a18c1919918c1982db08c5f,0x18c50a1919ad7cd97ce37c50a519198a,0x5618c5318c48d59c6cc18c9c6c5548db,0x9b69bd7ce97c708c6955c5c5f75c58e9,0xae9c75c50ae9a0d8a8ae9898a898a8a,0xf7ce9cd7c7b7cf97cf57c8a80a53c5c5,0xd7c0a7c89555691920e18c5d18c1ad56,0x228c5128c20d028c69f18cb0d553b69d,0x228c5d08c7f7cfd7c067c82d557c6988,0x167c55728c5b55628c6955d1d015c51b,0xd928c69828cb0dd1d82de08c690e7c5,0xc8b7c3a7c82dfa7cb28cf95528ca28c2,0x5b55c28c695883c695f95328cf08c8f7,0xb0d69b0d69b0d018c695f94a7c05d28c,0x95118c691e7c5a7c269b0db0d6969569,0x7c85038c5b52f5c5f28c695e28c69556,0xb0df920d8138c20d20d218c5692e7c6a,0xa7c8920d6920ddb3c20d115c20d5b569,0x6920d538c20d8338c20d20d9f7c3e7c7,0x5808c20d69dfd69694c5695b28c5428c,0xc5638c5b55af7c694e7cfb8a7c267c8a,0xd197b39bb5ff7c695e7c9a7c55695738,0xa1c4b7b49ba1cba1c9a09a285c0dad0d,0x441381d391249ba1c4a9a5b6b49ea87b,0x1d838c116fd81d81d112385c983c94d1,0x22f4a9129938cd0d4838c4916fd938c8,0x8c1b95c38c13b6b9b38c3b61a38c485c,0x8c116fde38c6fd1b38c585ca38caa1d3,0xbb922d49348cb9785c65248c16fd88f3,0x8c1d0d4922d448c49db649f38c22d1e8,0x96a9c38c885caaa9a93ba9a99ba92b14,0x79648c0d0d04d0d2d4da9da1ca9448ca,0xc179594748c1796557979985cd0d79b9,0xdb9a83c54294b91ea1c4179848c29ea1,0x2d9aea2a249848c22d2a02afb24bf0d3,0x11a48c22d2a2a948c4cb8722d2a492a2,0x9baf1179bafc85c3b7d79b83c3959159,0xbff9c7d6ac83c1e61baf7979948c4311,0x65fa1c17956a6a1a48c41e515a6a1115,0x8c4c48c460db48c095cfa1cf85c440ed,0x8c66111158c66b9b48c058cfa1c488d4,0xab179b9793b65458c1b95358cb956425,0x58c46fd1117944748c1796557979195c,0xc1aa295c6fd4c48c4658c2b16fd41795,0x98958caa11e46fd48758c16fdaa79158,0x8c655b9b94b9179c58c16fdaa44b58c7,0x9958cb98bb96bf22db9b9e48cb9efd24,0xcb922d22db92ab98bb9f58c22d8d58cb,0xd497b2a492a22d0e4922d493b558c348,0x6e1268c4922d22d168c2a068c494b922,0xbd58c43e179baf11baf695cbaf79f48c,0x795cda1ca979296e411bafbaf368c791,0x8c791be58c44aaa9a979aa79458cbbaa,0x15895c56a058c116e6468ca9da1caa36,0xd2c7f55468c6a111bf58c4655111c58c,0x5768cb9513b6f5db9668c1568c3b61d0,0x8868c6905751e0e83c6975bb648c5569,0xf9f9b68cf9656f96868ca95ca68cb1d5,0x1ce68c20b1cd68c2102211f95c68c180,0xc5695f68cba1b1cd68cbac68c0baba1b,0xa91b1ca9a90078ca9a9058078c695f68,0x49ec0c278c494900e4900378c490278c,0x8b181d17b3981d392c95cd0d3981d81d,0xd578c1478c1d0d393981d0ca2b1c441,0x95cd0d81d891748c2b1cb0939112b1cd,0xc2778c3b1cd0d1678c11d0d81d81d10d,0x3c94d1441381d3943678cb2d848c2478,0x978c81d878c114b1c81d81d112e95cf8,0xcf5d4a918978cd0d294878c2aeb14b1c,0x8c1668c0a5caa1e78c388b78c568cf95,0xa9d288c14b1c8088c14b1cf78c4b1cb7,0x88c4900d1e8bb9990c49a9db92a5c65,0x688ca91b288cd0d18388c49990c49db6,0xca96a9a9768c3a5caaa9a93ba9788ca9,0x249496b1cf9fbd1a16d65a95b1ca9388,0x6b1c888c49064904976b1ceb1a7b499a,0x8b897b1ceb33eda9a9294a9442929449,0xd248ca97b1ca9888ca96a9c68c9a5ca9,0xc9d9b226dd58c10a0cb9d6429481d008,0x348c08b1cdedf58c5e7d00baceda995d,0xeb992a06498b1cb88c0e49a88c49988c,0xd49068c948c497b492ea0c49b9d2db49,0x8c992aeb997b4949ea0cc88c491049f0,0xa0c4a99b88cbafa0cb88cc9de88c1ad8,0x9e7d49049049f88cfa0c2b888ca902bf,0xf88c49db6040d49268ca48c1e490b0c4,0xd68c44f92da9309a93a9379793310b0c,0x6ad9d964098c294a99b1cc88ca9a98a9,0xca96d88ca9a9d0da9e68cfa5c891beb3,0xb5c891beb3cb094d0d29198c294a9ab1,0x8d93ea96a9bb1ca9e88ca9d0da9a68c0,0x98ccb1ca9f88ca96a91b5c21da98d93a,0x39498c629398c2392]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := decSt W_tab 527 [0x3787b1b5ba279,0x2af6af349057e8a,0x703e99a951ce,0x50e655c0e47a747,0x50e4051cb5520bf,0x274cb7466ce7b,0x50e405e5e82bfd0,0x50e416070cc7d2b,0x703fdc7ed07a,0x50e40530e2adee1,0x50e40530e1e2634,0xe4e8e8de5a46c9,0x50e4054483a9178,0x274b4dda5bbeb,0x703e99a96037,0x50e4051b1c5f361,0x50e4051cb55207f,0x274b4dc705fe2,0x4780f1ce6d40884,0x2af21fde7f7175b,0x14dc997073ed8,0x4780f1d69aee6f2,0x22ac49111fee5,0x4780f1ce6d30736,0x4780f1ce6c64e89,0x4760999416a1b60,0x50e405e673c12ff,0x2af6af34906421b,0x703e99aa155f,0x50e4051b33ae0b9,0x50e655c0fda3ec6,0x50e415f2edb9833,0x703e9a8deb82,0x50e4051cc39f9e9,0xe4e6521f72ec41,0x50e4051cb55206a,0x2af6af34911f776,0x274b4dc705fcd,0x2af6af349120e10,0x274b4dc707667,0x2af6af34b7cafbd,0x2af6af3cbedd72c,0x14cf226633d0b,0x2af6af34911f770,0x2af6af34911f565,0x2af6af349053ec3,0x2af6b054740cfb0,0x2ad656fa3a90b9a,0x50e4051cb55206e,0x2af6af349053ec4,0x14ded07e92dd3,0x2af6af34905576d,0x14ded07e9446d,0x14ded0828bef7,0xa1bc10ae28,0x2af6de587b28905,0x14ded07e92dcd,0x14ded07e92bc2,0x14ded109a052d,0x14cf1a37aa4db,0x2af6af349053ec8,0x274b4dc63a71f,0x703e9c208301,0x50e4051cdcc8f5d,0x50e656121a5ef44,0x50e415f31202c9c,0x274b55f4c3d7d,0x50e415f2df6beb8,0x274b55f3f86db,0x274b4e51cfa6e,0x50e415f2df6beb5,0x275d43d40d656,0x703e99aab800,0x894a72787566,0x703e9cd27feb,0x7e7cc21f4f4c,0x36865d1a49,0x703e99a91206,0x36865d183e,0x703e99a91207,0x368650619c,0x703e99a9122c,0x360c2dd52f,0x703e99a91204,0x1556451b117,0x274b4dc706807,0x50e4051cb552ab4,0x274b4dc63b165,0x50e4051cb552ab1,0x274c6da9f4252,0x50e4051b124fc82,0x50e4051cb50f60f,0x274b4dc5f7cc0,0x274c6da9b0dad,0x6f3137034997,0x50e4051cb55209a,0x50e4051cb552174,0x50e655c0dc45c9e,0xe4e6504857380c,0x50e4051b124fec2,0x50e4051b124fee9,0x50e4051b124feeb,0x27795258eb39b,0x50e4051b124ff9c,0x50e4051b124fe8e,0x274c6c06f162f,0x6f311cd75219,0x50e4051cb55207c,0x274b4dc63a729,0xe4e650485731df,0x50e655c0dc45687,0x274c6da9f381d,0x50e655c0dc45683,0x274c6c06f1014,0x943b7976a9fc,0x360edc5d71,0x14cf1a55dc2d9,0xe4e6542ae26b09,0x943f5c01e326,0x722ffd7ae0bb304,0x6f31370773ec,0x28be1be0959f2a14,0x14e6abe78de0f,0xa27304efd4,0x722ffd7ae0bb2cb,0x3777fae3c41f0,0x37791ac6b1a30,0x722ffd7ae0bb2f3,0x6f31370773db,0x37791ac6b1a67,0x13ca9e55c6959f,0x37791ac6b1a2e,0x1af27304b5d,0x37791ac6b1a56,0x4801b012ee,0x2ad656f89fc3433,0x6f311d5a9c8a,0x2ad656f89fc342d,0x14cf1a37ae46e,0x14d0388095e60,0x6f311d5a9c8e,0x6f313a0abdb3,0x6f327117661b,0x8536d48c1e1fd1b,0x1312670199ad6b4,0x6f313a0abdb8,0x6f3137f9419d,0x6f3271176620,0x8536d48c1e1fd20,0xe4e65048da8cc4,0x943b79fa04e1,0xe4e65048da828f,0x1312670199adae8,0x4801b1cd5a,0x943d1cb99366,0x2d58e47d3adb69,0x14cf1a37aa4f8,0xe4e6504857e8d8,0x6f3137083953,0x943b797760f7,0x2ad6570e6721127,0x14cf1a42429d4,0xe4efc8da35ea6d,0x6f35d0cf0a2e,0x6f313707744f,0x29eb810332406660,0x145d06ce8c060b,0xe4fc0fae3e215c,0x8536d4a04b77bc7,0xe4e8e8de5613f9,0xe4e8e8c42a1a6d,0xe4e65048572e43,0x1367e8bdb9f7be0,0x6f3bc77ee74f,0x8536d4a04b77bcc,0x6f3279dd3a70,0x6f3279d083ce,0x6f3137077ebe,0x96d40f79c8f5,0x96d3f5499cd2,0x360f0afb1c,0x2ad656fa69b61d8,0x14cf1a66cfb19,0x6f372db750d9,0x94418a56aee6,0xe4eb6f64aaf5af,0x6f33b3ece4cc,0x995a95ca6dce,0x6f33b3e02c1a,0x3604b696b1,0x3603748263,0x4a7e88cb2f,0x47609994206e7a7,0x22ac40e366b54,0x22ac40ec63301,0xe4e65048f82ca4,0x2ad656fa3a95996,0x2ad656f8a19de5a,0x2ad656f8a19de54,0x14cf1a37af2d7,0x6f311d7846b5,0x6f3139cb2c84,0x8536d48c1e20b84,0xe4e61baa997a10,0x131267056ac1cfd,0x6f3139cb2c89,0xe4e8d6e8d85704,0x8536d48c1e20b89,0x6f311d7850fb,0x943b7a17af08,0x9406dbb8fc75,0x14dc9259589c4,0x4760999416a1b76,0x4760999416a5d02,0xe4ffc78234ea6c,0x2ad656fa3a90b77,0x14cf1a37aa4b8,0xe4e6504857656c,0x6f3137077407,0xe4e65048576518,0x6f313707b593,0x6f31370378b6,0x6f311cd77f2a,0x943b7976dd37,0x4760999416a1b28,0x2af21027ad7cd72,0x2af21027ad7b6d2,0x4760999416a1b2c,0x2af211479068f16,0x14dc925a258fb,0x2af211479068f10,0x14dc925a2425b,0x22ad60c64f771,0x2af21027acafe26,0x14d0c903f8066a4c,0x14dc91ce4c8eb,0x2af21027acafe20,0x14dc91ce4b24b,0x2af21027acafe2a,0x22ac40e296681]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelNA s15_T 7 s15_d_7_3 := levelStepA_fast (nl := 2492) (nx := s15_x_6) (decHints s15_P 3544 [0x1c398c23b229b1d2093923921598c1e2,0x98c2db1cb1d22239392db1c89698c2db,0x5a98c72289220229998c3ab29398c587,0x68b98c61d222998c61d2261d20b498c2,0x64659ac0c2b5c6d98c6c98cd96bf95a5,0xd98c01be98c1a8c60a8c564f0c18e98c,0xa8c694a8c693a8c69572a8c6961d2190,0xa8c195904a8c434f0c3a8c099f98c695,0x7a8c25643660939126626a8c03643620,0x52692e3d75586a8c5552052658a8c125,0xc3b5c09a8c0993d4f0cb1d589a8c2525,0xc1fb1c0b8c188da8cfb1c53f15908ba8,0x8c1ba8c4b5c25f2334b8c793230881b8,0xc1c587b8c0c1c6b8c09da2b8c30c1c5b,0xc1ab8c0c1c19b8c398c6b0909da155d0,0xc0ea8c69ca8c19ffd0d6d2b4bda8cbb8,0xc69eb8c7db8c6961d8b8c694b8c52cb8,0xeb3fb8c30b8c0ea3b9b8cea069698fb8,0xc12b8c55d1c8c036307b1b8c7b1b1959,0x8c220db3b8c72d6d5721c8c2691e02c8,0x6c8c561d7569589055c8c13c8cba883c,0x9c8c45b5cb906890b6c8c57c8c61d569,0x888cc8cd4db94d4d898c0b48c4bc8c48,0xd2392221222433d8c43ac8c81d8cd4d8,0xcaed5d8c2224d8c2aedaed4323aed8ae,0xdb9093c01edb97d8c2cc8c07d8c226d8,0xd8c6983d8c24b8c69998c00b0b9c8ca0,0x1abd8c4b9b2088888bd8c7ad8c561d88,0x4296b3b0d8c294b1d23cd8c793fc8c10,0xd8c4298945bf93afd8c6a3a3b1d8cb1d,0xc481e8cb9568c6b5c60e8c43a2941022,0x8e8c4b986e8cd4dd4d883e8c5b8c6568,0xde8c136b8cb93398c53e8c88ae8cd4d8,0xaedfe8c3ee8caed81b1e8c1668c7b5c3,0x8caed83f8c482ed2f8caedaa80f8caed,0x8f8c76d0f8c699b7b8c6e8c5b9b9885f,0xb95b9a0d76d6935fcf8cb9889f8cb9b9,0x6d5692bde8c8b8c69569df8cb93b2e8c,0x8cd4d88409c588109c69009cb98ef8c7,0xc1c3f8c5b10d9b8c3b6b93b6b9b94b2f,0x9809c2c1c709c6b989db9009cb92c1c2,0xd6b9f8c3c1c19e8c119b5c13091909cb,0x6c09c656688a09c13c1c709c67999d02,0x9c66a06d57bbf8c55f8c11ae8c54fb1d,0xb9429a9db9589b9b9eb36b98d09c5180,0xc4c1ca09c3b64c1c6f8cab8cbe8c8bb9,0x88019c407fcb9bce8c294b1d1b90bd09,0xcc0ccc0ca979bb8ca9768cbb5c3a4b1d,0x2f68c1e08e09ccc0c0b909c6aa8bcf8c,0x419c61d61d319c07d8c71ed575c1c269,0x2058d2319c9f8c691e27519cf9319c28,0x8c078c0eba8a19cba61d0919c288619c,0x8c178c7ca5775ba84b619cba093dba3c,0x8c58f19c870b3b719c787419caf8c74c,0x19c80f9519c695c8cf9f988129c5f9bf,0x2df8ccb8c722529c5429c22202f983b8,0x757697929c761d769728719788629c22,0x1db29c561d6928970271c6977a29c697,0x39c72787778e29c61d61d8c29c8d8c76,0x26e0339c778139c775091c9d8c761d70,0x7c1c009cbd8c6c8c7c29ceb8c2723a8c,0x21922252692690288739c788439c2087,0x93c26926926922698a39c26969269269,0x8d69109ccd8c692bd29c269233d58d21,0x1d57249c69208049c698886b439c2025,0x39cdd8c61d239c61d4a8c61d89ba61d6,0x9c61d849c61d749c61d649cba885b5b5,0xc9a8c2b629cba868cbae2d93dba00f94,0x9c769205888bb1b2b639cba00e93dfb8,0x39c778c1c209c7e29c7729c77f49c5e4,0x293c71dd359c7259c7159c77ca74babe,0xc787309ced8c5b0c8c3b8bb98c7968c7,0x9c5659c61d5520029c87b6b2b2b2b739,0x9c69839c5fd5409c5fd8c5695f955575,0x9d7f692dd5a59c58859c5695329c6bc4,0x9c8052bf29c69829c69c98cf9d1d5fdf,0x1c299709c12212223b1b7b2b049c6993,0x9902a2c59c9c1cb59c102439c29c1c9c,0xac1c4a99a9babaa9ba992ad59c539cba,0x9c6bae59cac1cb59cba0ba639cbaac1c,0xf9f916dbc1c069cf96839c809c616df5,0xbc59c60f9939cf9bc1cf980d4901d649,0x9169cc39c793379a39ceb3309f9bc1c0,0x2dd39c619ccc1ccc1ca9d68cabf3eb37,0xf11469c1dc1c1188269ccc1cb59cba19,0x1c4bc59c6132d049c819cdc1c6edd9bb,0x9c4922b9d2191928793123959569cdc,0x6a919c4149c4569cec1c369c201ec1ca,0x649c4094549c29894296b0449c6ad9d9,0xc1cb1dfc1ceb34f0cb1da9a68c1c5c0b,0xc6669cfc1c2bd59c29b1d89949ca19cf,0xe09cc49ca9669c3eda9cc0cb19cba769,0xd1c8d92c5cd96a869c3ed0d1ca9869c,0xa294969c0d1c2be59c6ba21dd49cd19c,0xc278cbaba769cc9dba8989babaeb3a9b,0x1d029cc09c61969c1d1c369cba0ba1d1,0x9659cf19c56eb36663c5cb1d296b1d5b,0x61d09c49a69c0e7d5a69c651f59cb1d8,0xb70c2b469c80f9f9b70cc69c329cb69c,0xb69ce9dd95d69c859ce9dd93bd95f9f9,0x69c6669c5959c129c5115c5cb69c6516,0xce69c49f955f9f96ad915a649e69c510,0x7a89722e0ca0008b0c2b569c806f98b0,0xa89179c77a200079c8a897f69c7897a2,0x9da09dada094da4479cb9b93da8279c8,0xd1cb9dab92d1c411b93b689079c2d1cb,0x1b579cf96279c15a86b0779c098579c2,0xd1cf91b11f99b10e6b3bd9f95a5a3a68,0xd5c3911393d1c3af96bf9393a5379c3,0x4d1c44d79c297b398b79c81da79c598c,0x9c298c21d5c4d1cfc5cd0d393981d0ca,0xb9189c392a79c089c4d1cd0d81d80bc7,0x913da389cb9c79c398c174fda289c29,0x15d1c1489c5d1c895d1c89109da64da4,0xa37984b4bb79c8984f5d1c09da38589c,0x95d1c5d1c895d1c0909da30909da309d,0xe89c09d89c798b89c5d1c89da38989c8,0xc20f79c2678c5d5c1aea099c0f89c189,0xeaea2eaea499c0399c285d8199cb9989,0xe85d00d489c1a994b489c1a991a0eea2,0xc1298b10909139188599c85d1aea3970,0x3a65a9b19b1f9089c6d5c3a5a39116d1,0x5a39cb095a6d1c3a1599c2b56d1c6161,0xaca36d49ba959999c390899c589cb89c,0x89c3ad93a2e5a798c778c7d5c3a5a395,0x9393981d5a1b3a5a699c3936d36d5b5,0xcad5cd0dd0d81d894d1c748c79a99ccb,0x81d8c99cb79cd0d0e81db99c2bd5c4d1,0xcb1d0939239222b99c1e2e99c4d1cd0d,0xd1cb1d2289f99c27d1c7d1c23b229189,0xa9c28989221a9c792cb090923920a9c7,0x9c9b1e2d99c2ed5c85d221a9922ea222,0x85d85d25a9c9b24a9c223a9c85d9b298,0x9c1a991a1a99eaea2eaea2ea9926a9c2,0x92887a9c85d85d1a99ea239285d85da8,0x99cfd5c3a5a8936d129293a0909aa9c3,0x3a5a7a9c36d36d8b89c3ad93a3e5a0be,0xd90e5a36d1b3a3ad9da9c5a5a8ba9c1b,0xb3a9c395a3a3ad93e5a36d0e5c1b3a3a,0x89c70d3e5c479c312936d1b3ad95a5a3,0x2e5c60dd0dab298d1c59ab11ea9c60d7,0xa9c60d60d3b389cd0dd0d898ccbf8d1c,0xd4b1a489092b9c291b9c8d1c60dd0d8f,0x5b9c9d1c83b9cb9989c00d0b9c6e5c10,0xa10d4a10d10d4b489c1a1a00d00d1a1a,0xa8b1091616186b9c9d1c10d4b299d1c9,0xad1c141d41d553a3a1b9cebf41d579c3,0x79c792944595941443aad1c13a6b9c29,0x4b0e795b689c7979c3daa79798e5c796,0xaeb2206b03929923923abd1c79797b9c,0x22243b208b9c580c1a39222b9c099c6c,0xd9b9ccd1c3b2224cd1c224591a9ce89c,0xdf9b9c18b9c5aab9c439099c39f89c31,0xc2e0d7220201e240dfbf80d01df901d2,0x4a9c199c1e20bb9c580c9b2223b9c499,0x99c1e20cb9ced1c4a22594b9c4a224a2,0xddb9ccd1c9b2245b9ccd1c222a25a9c2,0x599c4940d994a4925b9c2499c2399c31,0xc88bb9cf980d8eb9c01d4901d6b9c01d,0xd01d1280d01d80d4940d40d01d01dfd1,0x911c9c5a799c529590c9c39fd1c80d01,0x62bab9c551e14e651f5c53ad9116656d,0x115a2f5c51d2c9c879c1e1553ad911cb,0x305918f5c0e1c51d15afb9c5951d0e1c,0x934c9c11e1c333c9cca1e1c148b17b39,0x1959412e1c35c9c34339f5c344167b32,0x9923c9c99799990990780c459599a2cf,0xd915d9bbd9111616c9c780c0e8595c9c,0xfb95c9caa433e1cd916c9cd959d9194f,0xeb7b49497b494e1c2a24a4e1c8bfb2a4,0x6c0996197c9c02a494e1c49492949ea,0x7b4999ea2e9927b495e1c8c9c02f98c0,0x206c45930ca194297b39495e1c0e8597,0xc9cb4f5901911945989c9c4591306c19,0xdb496e1c4a5b5976e1c499a9a06e1c0a,0x89433cf2bb1959359339bc9cb06cbb19,0xcf496c9c7e1c1d95cf1909a304cf4a99,0xa4a5b599acc9c499a78e1c494a28e1c6,0xb7b499e1c9a299992994b997b498e1c9,0xc4a9999299992499e1c998b39994b994,0x1e990dc9cae1c999929994a994a99ae1,0xe49be1c998597b499999be1c999a79a2,0xc49dc9c4917b49ce1c80d49ce1c49f91,0xc9c19b8d9016c8d9bbd9d9ab8d9a9ce1,0xc5757e97a57a2722e0ca000de1cd9d9d,0xc4293982d9c51d9ce90d9c77a2008ec9,0xc6689fc9c5b9da1eb34d9c6b93009ec9,0xee1cba33a9ba332946d9c65b91b945d9,0x11b11e67d9cee1cba36b39ba5b891d9c,0xcb5404357d9c1b1f92b52d9c5f93bd91,0xe99ea99299992dbd2a02a22b16c0992,0xad92e68d9cdbd0e8bdb1a99799eb99eb,0x9d918d9c2b1e515a9b119b1c16c3bd96,0x4927cfdbd2299229d9c6552243092b5d,0x9c2dbddbd22a222bd9cdbdad9c2fb222,0x92dbd497beb99eb99eaea2ea299ea2cd,0xe1c33296e4ed9c49dbddbddd9c99ea23,0x4b331bad9c394aaa92e38a8cbbaa8cff,0x551119b15c4f56ad9117e6fd9ca9fe1c,0x326cea2190e9c55fd9cd9111bbd9ccb6,0x490f1c2e9cea397b490eea20f1c1e9c2,0x93909a91f1c32e9c393309426c1e349,0xd9c6210d7b2a2b60d70d4526c3d9c659,0x26c8bb93b533e9c660d70d626c4d9c15,0xd494900d00d49492f1c10d4e9cb900d8,0x9c793796b0909795e9c492f1c49db610,0x1c79795e9c6a979c3daa7979926ca96d,0xcaeb224290e9c203923949223922a93f,0x3931d9d9c7e9ca80c6e9c39223e9c059,0xa7e9c6c0df26c4bdba994f1c36e9c31a,0x2a21e9c20ea3e240dbd9cacf49f93b55,0x2a22a9e9ca80c8e9c2224e9c02e0d722,0xc998e9c0e991a0e99231dcd9c4922f1d,0xe9c5f1c9999322e9c99c0dc0d99995f1,0x8d9c49496f1c01d9e9c4949db49db49a,0x9a96f1cae9c49db6201d40d40d49494b,0x1dd9d9d4fa97d9cd9d93a0e0b090b09a,0x9c591d09da3fad7f1cd9d9ae9c6321d2,0xc91dce9c0909246c91da36c09fad79be,0x59fe9c9a446c0591f9cdb91d09888de9,0xf4f3c481d342981d546c09090f9cea59,0x6c094c79cda178d6898f1c6381d53fec,0x8f1c1883f9c092f9c1ba8c746c8f1cb3,0xb390caf80c4297b39599aa46c596f9c1,0x87f9c594f9cfa8cb46cf80cd36c8f3ce,0xaddadbf9c59599ae36c1959af9cf80c8,0x84b7f9c595f9cea87dadeb999a0cf9cd,0xc19f36c093911919eb37b3959ff9cdad,0x9f1ceb30909294119093b8f9c5911c46,0x93b9f9c590b8cd46c9f1c046ceb38b89,0x146ca8f15af1c6ad961116100ac9f1c0,0x981d3639af1c00ac13baf9c59fcfaf1c,0x599aeaeb1a4aea439433d0db80cf46c5,0x32156c7933d0d1fd2b13343a3ba92939,0x793096b09bf1c3310ac39339eb33792e,0xd4a4aa2d20ac4a4a2356cb8f4a0bdd2d,0xa2d4afb3ea1aea4a4a99a2d4a10ac2a2,0xe79456c7951d7979cb679793930ac4a,0x96da51de4d797930ac37951d797951d,0x50acda2f9c389c40ac5b8c556c09c79c,0x1da63dada40ac13f9c6b8c1656cda4da,0xac11bf1cda60ac409dabf1c1bf1c91d,0xbb95f9c9b8c490df1bd09b980ac65097,0x2da2d4960ac4949a2d8bb990ac49a2d8,0xac294309a0ac4949a2ddb649489c49a,0x6f9cbb8ca9956c3dda94351da94689c7,0x9a9e4da9a0ac6aae4de4da9a979e4da9,0xa]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := decSt W_tab 527 [0x14dc9259589af,0xa1c8e5677d8c7,0xa2248119d2,0x14dc9d4188521,0x14dc9259589a9,0xa224810332,0xa224810127,0xa1c481f49f,0x14dc9259589b3,0x10d858f66ec,0x4760999425ba93b,0x476099a7b86866b,0x479a5c955136a96,0x4760999416a1bf5,0x3e22c58583771924,0x47609994165e890,0x47609992739ef04,0x4762ea383d94d11,0xe4e65048572dc6,0x22ac40e369480,0x476099a7b868670,0x479a5c955136a9b,0x4760999416a2640,0x1e2f0232489b07,0x22ac40e362769,0x22ac40e2970c7,0x22ad60c6501b4,0x6f3137077e41,0x22ad5f234d591,0x14cf1a6a84f67,0x3c37425ded,0x6f37a7e6940d,0xa17dd4ce6942,0xe4f5d153f6a943,0x6f38bf10fbf8,0x2ad657160949dbf,0x14cf1a45f94c2,0x2ad657160949db9,0x14cf1a45f7e22,0x6f32f3f3061a,0xe4f07c714c53f7,0x6f36280c49ff,0x8536d48c2c696cf,0xe4e6521f6eb971,0x1312a38dd5c1de8,0x6f36280c4a04,0x8536d48c2c696d4,0x6f3137ec5578,0x943d50926e6d,0xe4e6504889fdca,0x6f3137361164,0x2ad656fa3a90b7e,0x2ad656fa3a92201,0x2ad656fa3a4e524,0x2ad8a79e61849a5,0xe4e65048573a96,0xe4e656c1e71d01,0xe4e650485739ff,0x6f31370773d5,0xe4e650485739dd,0x6f3137078a58,0xe4e650485739e1,0x6f3137034d7b,0x6f311cd753ef,0xe4e650485739df,0x943b7976b1fc,0x2ad656fa52ab161,0x2ad656fa3a92410,0x2ad8a79e64b0d8c,0x2ad656fa52ac806,0x2b06dbe1addf039,0x14e6ac73684c4,0x2ad656fa3d7a907,0x14cf1a38773f4,0x14cf1a3875b7c,0x2ad656fa3d7a909,0x14d03a1e4d33a,0x6f313736115e,0x360381512d,0x3603a31f86,0x6f3137361160,0x4801deb073,0x2ad6570ddb8bdf8,0x2b1019fb7525ad0,0x2ad656fa3a90ba5,0x17c8fc06c3c04603,0x2ad656fa3a4d8ca,0x2ad656f8978df3e,0x2ad8a79e6183d4b,0xe4e65048572d8d,0x2ad656fa3a915f6,0x2ad656fa49a9b84,0x14cf1a37aaf52,0x14cf1a41fecf3,0x2ad656fa3a9160d,0x2b1019fb7525ad5,0x2ad656fa3a915f0,0xb8dd63c9b5338,0x2ad656fa3a915ab,0x14cf1a387658f,0x14cf1a37aaeed,0x2ad656fa3a915a9,0x14d03a1b63fda,0x6f3137077e08,0x14cf1a3875b99,0x36038138d2,0x14cf1a3767a48,0x14d03a1b20b35,0x6f3137034963,0x2ad656f8978e986,0x14d03878613b7,0x2ad656fa3a90b74,0xe4e650485731ab,0x2ad8a79e618417f,0x14d0387860d9c,0x943b7976a9c8,0x360381c470,0x2ad656f8978ec4c,0x2ad65760308ceb7,0x2b3761e9034c768,0xa1c22356b5776,0x2ad656f89abaf80,0x6f311d0a17d7,0x14cf1a3a9424e,0x3603a31f87,0x2ad656f8978ebb5,0x14cf1a37aa4bf,0x2ad656f8978eb93,0x14cf1a37abb42,0x2ad656f8978eb97,0x14cf1a3767e65,0x2ad656f8978eb95,0x14d03878615c6,0x6f311cd753f4,0xa1bbd21c3d,0xa1bd3516cd,0xa1c8dedc7f298,0xa1c8dedc7f08d,0x14d0c82c7e9c5ca5,0xa1c8df678c9f8,0x14cf1a4fc4aa2,0x2ad656f89abaf7a,0x14cf1a37abd51,0x14d0387b8d9ad,0x6f311d0a17db,0x14cf1a4fc6147,0x14e6abe78f4b4,0xa273050679,0x14cf1a3a94248,0xa1bbd133a3,0xa1bbd11b2b,0x14cf1a3a9424a,0xa1c4b09209,0x3603a31f8b,0x14cf1a37aa539,0x29ec5ec39eb3974a,0x145d7286dbe881,0x2ad65717ac09746,0x2b1019fb745a223,0x14eb29481d513,0x14cf1a37aa4e6,0x17c9d9c7303376ed,0x2ad656f8978df3d,0x14cf1a376720b,0x2ad656f8978df3b,0x14d038786096c,0x2ad656f8978df43,0x6f311cd7479a,0x14cf1a37aaf37,0x14cf1a46c34c5,0x14cf1a37aaf4e,0x14eb29481d518,0x14cf1a37aaf31,0xb8e41f4eb35ae,0x14cf1a37aaeec,0xa1bbd1253e,0x14cf1a37aaeea,0xa1c481fea9,0x14cf1a37aaef2,0x3603748c2b,0xa1c481f49e,0x6f311cd74fd6,0xa1c47dca44,0xa1bbd11b48,0xa1c47dca04,0x14cf1a3767a4d,0x3603705786,0x14cf1a37aa4b5,0x2ad656f8978e361,0x6f311cd74bb8,0x14d0387860da0,0xa1c54d6096,0x14d0387860d92,0x47e77feacb,0x14cf1a37b3cee,0xa1bbd1a6e6,0x6f311e10d659,0x6f33655c3f7d,0x36049070c3,0x65ae7bc760f74,0x316555065c9,0xe4e8d6e9c998ed,0x8536d48c2d34d72,0xe4ea1a11d0343e,0x1312a6ebde2d72b,0x8536d49fbfe2898,0xe4f3a499312ee4,0xe4e8d6e8d3d638,0xe4e8d6cea7dcac,0xe4e65048572db9,0x136599374825b91,0x6f327123dcf6,0xe4e8d6e8d808cc,0x96c219f780e9,0x360382a0b5,0x3606ea3791,0xe4e6504857ff82,0x6f311cd8198f,0x8536d48c2e0020b,0x6f313805b86f,0x8536d48c1dd8abd,0x8536d48a7b19131,0x85392530450ef3e,0xe4e65048572d9b,0x8536d48c1e23add,0x40b614ab13eab,0x3e2661b597206898,0x8536d48c6801890,0x17cc9836d7699577,0x8536d48c1e1bd53,0x40b614ab0c121,0x8536d48c1e1bd54,0x40b614aa40a7f,0x8536d48c1e1bd51,0x40b7348df9b6c,0x8536d48c1e1bd67,0x6f3137077ebd,0xe4e65048572dc5,0xe4e61a5f2c59b7,0x131266f0b3efca4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelNA s15_T 7 s15_d_7_4 := levelStepA_fast (nl := 2492) (nx := s15_x_6) (decHints s15_P 4040 [0xcb80cc56c45f09be9c5b80c09da3b0ac,0x88f0ac8789c8d0ac60db80c79c0acd56,0xda7930e79c0acce9ce56c79821acb80c,0x951ac09da79da79541ac79cf1ccf1c09,0xe9c91df56cbf1cdada3797961accf1c7,0xc09dada79bf1cdb91d0eda379d0ac09d,0x66cdaa1ac7991ac09bf1c91dda3871a,0xd591d090eda3dae0ac09ee9cb1acbe9c,0xc3e1ac09d1ac91d09c1ac0edb91ddb91,0x4dd7912ac0902acd2d5a2da2d0909f1a,0x1ac4a0f9ca2d466ca2d366c4a10f10d,0xac4a10d832aca2d22ac989c71aca2d3b,0x1ac10d4aa2d10d872ac4a62ac0ea2d52,0xac809a2d4aa89cc1aca2da2d4aa2d4a8,0x9609eb309eb3090988a2ac4aa2da2d92,0x97991d09097911ac09db91d566c83090,0x9d2ac6b09db91d91d5b22aceb309da0,0x21ac91d666c91d0920f0909cb0e0961e,0xb32ac09db91d91d0991ac09db91d092b,0x56b090979303ac798e2ac91d91d09095,0xc79e4d79a1ac1e7931ac766c79293793,0x7913ac79e2ace4d79b2ac79d89c79e1a,0xd866ce4da930f793aa979e4d7923ac79,0x796b42ac093ba9e4da9e4d3ba91f9ce4,0xcf1ac00f66cea019f2aca9e4de4dd2ac,0xc19597b3980ac39cf9c5933acab79bf9,0x9c276c59219eb39dad176c1902ac0076,0x514aef9c376c40f09badf1c0922ac2df,0xc60f195909af80c049ff9c476c50f1f9,0x2ac494a09a0492ef1c9a0ef1c32ac576,0xa09a43ac1a20ac0db49ef1c4a5b594a5,0xc4b7b49ff1c62ac9a9ab3d9a9a090ace,0x2c9aea29a9aeadb49ff1c4a5b597ff1,0x2c4a39ea9a002c4b9992ac494a9a20,0x2c2e9c99102c4aba102c4a990e4adb49,0x9202c4921e4924a53ac102cfb3ea4a10,0x9202c53acdb6ea49202c4980d202c49f,0x9a302c302c9a29a79a4a999a9a7f9c04,0x3e4d3ba949302c4a5b59eaa2ac494a49,0x9402c402ca900ac676c2bdd951d3d9a9,0x973ac09eb363ac6b9a9402ca953ac63a,0xca2e0a3ac65b91b9493ac648983ac5b,0x89b3ac2087583ac8a89780a572e98900,0x9b3ac502c21331233959d3ac5c3ac78a,0x3ac5f93bd9113bd91e61502c2328b111,0xa09ab76c099bb19590bb5f93a1f9295d,0x2949602c0e9929ea9977b493e99602c9,0x2e3e3acd76c73ac3e3acc76c63ac93ac,0x6c4b1a8904ac2941702c33f3ac702c4b,0xa492900d1af3ac4aeb1a802c14acb9f7,0x86ca3aca929434aca94424ac49802c1,0x6c99a02ca9902ca9a924ac29aa0ea979,0x4caa02c04ac0297b3949586c99299968,0x299b02c44ac3354aca02c291a44accb0,0x999a249a02c99886cf93b554ac6786c,0x9974aca02c1a1a64accb0497a02c14ac,0xc02c999937b4999f0d99c02c64ac2299,0x2c80d49db69940d0e49d02c74ac3e49,0x60dd0d70d4d0d796c84ac4309390939d,0xc44e7f94ac3194d52d44434e7fc1f394,0x3ac452da4ac52d460dac8c896c52d096,0xb4ac2aa96c2a0429e4ac52d488b4ac4e,0x6c6a63ad0d79b96c2b131bc4ac2a1a44,0x5ac60dd96c7905acd0d70d4e4ac6ac9,0x2915ac7b3942a1a6cd48cb94d0de96c1,0x9cec8c2a6cebd296c2a904c6b0caebd4,0x396cb9b9bbb9455acebd8825ac4ebdfa,0xd3d22d2ae48c09a265acd3dd3d4b942a,0x94395995acd3d83b25ac4d3d0b9ccb87,0x3119b7d11f48c360d395960d3a6c17b3,0xb2b35ac4b7dfc8c4a6cb7d496c79a04c,0xb8b89e02ceb3d0d4b94ab294b5acb7d1,0xace02c0b2b45ac40d8c5a6ce02c596c9,0xac6d9c7d1d8c6a6c3a66d0dd5ac029c5,0xcc7d696c6ab04c5c7d66058cd915a8e5,0xac42939484acc7d80b2b55ac41b9c7a6,0xd56130962a10ac2a10d1a7b2acb00906,0x2a4acaa6c791e34c1f16ac4394ac1141,0x2aa437936aca5d3326ac79a5d33792e3,0xa10d2a2a1d2a46ac2c4acca6c2a593c4,0xd2a56ac42aa1df3ac992aa1d26aca1d2,0x337932d4acda6c79359eb2e32a66aca1,0x3386ac0913437976acfed356ac479fed,0xa62d62d6a41d6ae4acea6c6a693c3d91,0xd94d2244232396a62d6a866ac46a62d6,0xe2878c21b6ca1d22793c9922296ac112,0xa1d2c6ac2a222b6aca1da6ac2a1da1d1,0x992aa1d99eaea2eaea2ea992d6ac2a1d,0xe48f6aca1da1de6ac99ea23920ea1deb,0x2c3e35d8c978caa2b6cf02c3332e432,0x1093918817acf02c4b332ba6ac394aaf,0x16a162d9b19b16d8c13b6cf2f162d433,0xb0919b147ac62d17ac5af6ac62d162d,0xa62d4b6c62d6a993cd95a9b162d157ac,0x62d27acd95a5a3bb6ac3916a62dd93e5,0x2942942996ac365ac020cb6ccb0aa62d,0x79367ac2d3deb6cb9aafb20db6cb9894,0x891ab92a294275acfb6c19fabd79202d,0xf03f6af956a3a1aa6acba85ac0c6c4ba,0xaa43a77ac02aebd0b6acf995ac1c6c29,0x9b24a4b9c22a087ac7b2ab92c6c2af7f,0xc4ab9b997acb900d00db9b98bb99a2eb,0x2a0112c8b7ac012ca7ac29b9012c46a,0xa02a02a492a2a112cc6ac2a220acfbbb,0xac027b2ab9f7ac2ae7ac112c2ad7ac42,0x9c212cfb22a2a7b2ab92a02a1ad6ac08,0xa28ac212c2a18ac47212c8b9aea2a25b,0x38ac9a4a10d499a24afb8b29a4a2a1a2,0xf0d13d499913d13d18ac213d1ba7ac28,0xa7beb1a2a1a2a1ab9868ac13d58ac31a,0xa2a312c4ae6aceb994a2aba312ceb0e1,0xc4a49f6ac7beb1a2a88ac312c58ac291,0xb9c28acf9e1d1bb7ac9980deb1a9998a,0xd0b68ac81a40d0ee1d498b66ac01d496,0xc992a72a492ab8ac9a2a225ac0a8ace1,0xa2a24ac2a2a42d30ac2a7b9c42d2ac7a,0x979f4ac3c6c6b1e09a8ac42d2a78ac41,0xb36e592b1412c0938ac419412ceb36b0,0xcb67ac59ab19191eb3eb311194c6c19e,0xc6c309eb3311e3137937933111919eb3,0x979c8ac512c58ac29379512c79a5ac5,0xd0e0fd6edb5ac6c6c63f08f3e1311331,0xb17987939397959d8ac0fd4b68ac6332,0x33ba97979f7d7c6c79e93c0e79379192,0x92966a17ac3a629294d8acf7d7978ac4,0x6ad96ac5ac8c6c6a956a16a3a6aab0b0,0x4cb093a612c2b88ac6296a612ca927ac,0xac3bd96a3a16aa943ad9137acd5ac029,0x6c65636e8ac1e511f8ac3a47ace5ace8,0xa3a5198ac293a551bb86ac1e9df5ac9c,0x6c6a3aa93ad93a51d56a6a9116a6bf96,0xc1944595914d3a1ba8ac466a3aa93aac,0x445959b8ac77ac19192e44e591119bc6,0xe6c19ac60db0ac7e6c809ac70d111919,0xac0eb9712c39acd4d9e6cf5d69d29ac8,0x13479ac712c69acb959ac449ac460dc0,0x9acab1169d4d0ac789c70dae6c89ac13,0xe8cbe6c52ded6cedf60d60db9352d092,0x9ac40ac60d60d52d60d3b389c60d60d3,0xcc9ac2ed1852d79d3b9ac52d60d60d89,0x8e9ac452dd9ac52d444e8cce6c52dfd6,0x39acb78c0e52d6bd2aac60d41aac52d8,0xb78c52dde6c52d0e6c52d83aac60d42f,0xaac52d52d85aac60d52d52d60d2b1e8c,0xaac0f6cb948caac52d52dbaac60d8887,0x1f6cebd2e6cb9eaac29689ebdeb342a7,0xcebd8faac48b3b99acf0ac2a59ac8e8c,0xbacd3dd3d42a9aacb93e6cb970d481ba,0xc49b3ba9ac01ac89d498d3dfb10d4b93,0x11ac2f6ceb347bac30985bacd3d3bfaa,0xcb7d4e6c99d102db7d60d88bac30960d,0xc6298abacb7d2b0bac47969ac9e8c3f6,0xac8dbac63acaacae8c4f6c06d6d0dcba,0xac6a79ac5f6cc7d5e6c5c7d141dd0df5,0xd444b94b94fbacc7d3b2b1bac4ab4bb9,0xe8c6f6c812c6e6c07fbbaa812ca979d0,0xf6c912cda3fbac812c3b2b2bac431acc,0xaa912c444dada34b3449ac4b9c78caa7,0xb9794481cac912caada30cacb94912c4,0x44db50ac79aa79444b9d78caaa0da12c,0x944885cacaa4cac793cacb944aaa12c4,0xacb9b12cb12cb90cac5b10d2a51ac2eb,0xc316b097979b92a9cacb12c8cac4b93c,0x2c8cac4794cac79c12cc12c7969ac9f6,0xcb1de9d3b3b1cac514cb1d7979acacc1,0xc12cac6a41d6a6a79acaf6c714c6a614,0x93da6a6ad12c89cac457cac6ad12cd12,0x3b689ccace12cb91eda094da489acb9b,0xd13fcac38dcace12cb9dab9e12c411b9,0x1ac989c00da9acef6ccdd10d5b10d412,0xd00d10d10d2daca1d1dac10d0dacb97,0x81ac60ac10d10da1d10d4b489c10d490,0xc09116096183daca1d10d10d4a1d2a49,0x5541d41db9acff6c141ddcac41d315da,0x94409446dac62d141d3dac462d11141d,0x979c3daa7979007cd1f79ecac7934410,0x79794dac4a1ac70ac7979aa795b689c7,0xdac1eda6bc9ac3aac307c3da6dacf12c,0xdace12c4879d9dacfe8c1aa8dace12c7,0xacee8cf78c407cda8cdace12cbdacdaa,0xdafdaca5daa0ea5d13dada5aacfe8ced,0x9ac83eaca5d507ca5ddada3880eaca5d,0xca5da5dda385eac791ea5d0eda3797bd,0x8beac112daaa1da1daeac39eac7987ea,0x3f8c088ca1d907ca1d807cadac10d448,0xeaca1deeaca1d5eaca1d2a9bf9ac9aac,0xa1d10d5fac2a882fac0ea1d1fac10d8f,0x1d6fac10d4a1d2a1ea1d5bfdac10da1d,0xda793dada3dada3da9fac2a87faca1da,0x1efed799b0aac4f8c188cfeda07cfed1,0xd1318cfac798afacfedfed6beeac4379,0xd62d10eac162dcaac5f8c1b07c331162,0x6ac162d5dac141d18efac62d1b7fac62,0x41d6aab1aac62dc07c62dcdac41d3bb8,0xbc6a62d62dbfac41d7bfeac416a1e62d,0x8c288caad07cf12cddac7932e412e400,0x7b0fac44aaf12c5b2eac79f12caa797f,0x9441689022ceb30befacf12caacfac79,0xa41022c1810bc410941017c022cf07c0,0x122c2a494a8bb9122cb920bc217c4b9a,0x1ac827c10db991db9492a49122c49449,0xbacdb6b949427c30bc8bb9927cb9a9df,0xbca9d42989a9dbeac09da40bc380ac3,0xcab296589b9b9eb34b970bc660bca9d5,0xc80bcb94690cceac12ac0eb9a27c690,0x9309b0bcdeacd3db9b27cb9aa890bc69,0xd4930922acc27cfb10d02deb3c0bcb94,0x527c791b50bc102d02d13d13d8d0bc10,0xbc13db98cac4bac709c4913dd27c13d,0x63b809c49e27c60bc651ab911bc6b98f,0x6a90bc55e1de1d10b1a71d31bc4921bc,0x9feac9cac5bace1df27ce1d627c4965f,0xa0bcaa1a51bcb92aebd441bce1df0bcb,0x791a8861bc2a2bac40fac2a6bac037c4,0x42d727c56f5dd70bca9c3daa42d42da9,0x41bc42d01bcb942ac909c388c42d137c,0x10db98bb92ab9891bcb9b900d00db9b9,0x2ac494a222c8bb98b1bca30c10d35b1e,0xc49222c49490949d1bc0e49222c1dac5,0xc498bb9b900d00db9b9f1bc8bb9b9e1b,0xc12bc8bb9a9d02bc49322cdb6b9492fa,0xa9d2a97ac00da9d3fac49822bc10d90a,0xd00db9b98bb962bc11bc52bca9d42bc,0xc4fac72ac72bc2ab912bcb9b997acb90,0x72bc2ab9212c892bc690c82bcb9b9690,0x42a212c49b2bc2a10d5fac2a2dac82ac,0xbc494a00dfb10db92a2ad2bc212cc2bc,0xd92ac494a49fb10d13dfb10d2a4949e2,0x4903bcfb10dfb10d49f2bc4913d3fb10,0x90e13d492b2b42bc490e13d10d13bc49,0x9e1d0e8bb98823bc4913d13d113d00d4,0xdb6e1d497fac494952bc49e1d1a1a494,0xbc1a71d98ac49e1d73bc0e49853bce1d,0x1d498fac3dac49e1d2b92bc0ee1d49b1,0xb9883bce1de1d23bcdb6e1d00d49e1de,0xaa2bc42d1a1a2a7b2aa3bc492a2afaac,0xbc42d33bc42a42d2a9fac2a4dacb2ac2,0xbc1bc1a8e3bc42d2a8c3bc2ab3bc2a83,0x2dc2aca0ac5e9c42d42d4b02bc0e42d0,0xe62b53bc42d42d3bf2bc442d7b2a42d4,0x5509da3eb3797bac5237c509eb366091,0x93ba931e79404bc7955eb3e2bcc0bc66,0xca9793ba979337ca9797904bca9793ba,0x37c8309eb309da32e09a9f7df2bc3d2a,0x91d03bcd0bc6309097991d798bac91d4,0x191d537c412c1090910910914bc7991d,0x12c91d13bce0bc40979412c11799bac1,0xbac0fd637c0fd4e134e109124bc2b114,0x834bc0fd0fd23bcf0bc61110fd0fdeba,0x7924bc0e79337902d7954bc79da36b09,0xc797934bcf7d33bc479f7d79bbac737c,0xbca93ba93ba93874bcf7d7964bc79cfa,0xc42b179f7da9b09ca9f7d837cf7d7914,0x6c09c8951091344bca9f7df7d43bc01b,0xc65111bca9ddfac1cbacc09c6a37c429,0x4da93ba994bc3aa93aa9efac3a3a194b,0xe114da953bc614d0ea9e09ca9b37caa1,0x1bc65bffacdbacd37ce8ac1e66a3a551,0xdac0e09bbebac5e37c5660e09a4bc512,0x6a8b4bc5566090973bc31bc5531e6095,0xc6afbacf37c0e3ab4bc56a116a6ad4bc,0xe4bc6a14d9b83bc46a14da900bc6a6da,0xfa914dc4bc0ea9a4bc14d6af4bca96a,0x93bc41bc4a966aa914d14d047c14da97,0xb9eb34b9b9247c422cb914d14d44bca9,0x4bcb9b9422c403ac4ab2968905bc422c,0x910914411aa347c522c0914d4bc422c5,0x5e411522caa109a3bc51bc4411414090,0x422c25bca979019c647c422c547c15bc,0xc422c64bca0bc61bc413ac3abbaa35bc,0xaca97979aa79747ca93ba96b09444e4b,0x3e4a9522c7979c3bc43aa97979aa7923,0xbca979aa79119cbbaa847c522ca96b09,0xbca9522caa24bc79d3bc71bc44aaa945,0x55bc219c788c947c89409094415bc4f4,0xc29aa65bc3a211caa211ca97951d793a,0xaaaa47c211c51d794e43a3a211c7be3b,0xbc79f3bc81bc294aa0e3ad979aa4bd93,0x994a670cba59222591e23ad9211caa84,0xcb041a75bcab79bb7c01d4936ff9ab7c,0x99aa00db7c992c6f2049cb7c09975bc5,0x92fb7c80df9d6ff92b7cba892929eb7c,0x6f379c6f02b119c6f79aa7c793879395,0xc6ad9f96a68a5bc6a66a495bc1a85bcc,0x6e0d6f3a6a85bcd6f05d6f15a9b9cba7,0x446e066191909095959002e609093e59,0x4894cb096b0665544110066291e46611,0xea9ba8989a91b0909a93baa9a99ba929,0x93239988c20c7c253da9380ca9baa900,0x2988c21c7c53d22992253d253d94d287,0xc9d4922c7c2b9d8d5bc53dc5bc230bc2,0x6d5bc494c7ce7d00c5bcfa0cba3c7cba,0xc81d2a88cca7c06bc31df96b7c65f5bc,0xbc53d816bc53d94d53d79340bc53da88,0x5956bc66bc7965ac56bc306bccf9c836,0x9350bc491249da7c395976bc597b3939,0x6bc4293294196bcb9d86bcb9d019b9d7,0x9c9deb326bc3b88ca9bab88cea7c294a,0xbc5a490c6bc03edb6bcc9d86bcc9d08,0xd6ad915a36bc5adb6fa7c0f9d6bc0496,0x223946bc60e6bc6e7d0b96bce7d05e7,0xc049622c4a2390499a2239229a29a299,0x399fb309c0bc6c7c9a193907bc09af6b,0xc4901d32d16bf9499b17c7c4a9992deb,0x8c7]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := decSt W_tab 527 [0x6f3137187a7d,0xe4e6503fb313d3,0xe4e6503fb31337,0xe4e6503fb312fa,0x6f3114332d07,0xe4e6503fb312f7,0x943b70d28b14,0x6f3137077e34,0xe4e65048572de2,0x131266f0b3efeb3,0xe4e61a5f2c5bf7,0x6f311cec8276,0xe4e61a5f2c5c1e,0xe4e61a5f2c5c20,0x65ae7bc760f6a,0xe4e61a5f2c5bc3,0x9405904bd3e0,0xe4e650486c621e,0x6f3137077e16,0xe4e651eb1af8e9,0xe4e61a5f2c55a8,0x6f311cd747a4,0xe4ee2bcb825e16,0x131266f0cb3e1c0,0x131266f0b3ef89c,0x943b798bda3b,0x943b7b5584f3,0x131266f0b3ef913,0x13129cd1c4eab62,0x131266f0b3ef898,0x9405904bcdc5,0x14153521127f305,0x6f3b104b1474,0x1de511640e5a69,0x6f311ced1a9b,0xe4e650486d008b,0x943b798c78a8,0xe4e8d6e9c998f2,0x8536d48c2d34d77,0x6f313d56109f,0x6f3137f90c1b,0x6f330e1f09ed,0x943d6abe67fa,0x6f313f9ee1e9,0x23abe1809b66c1,0x6f3137194bbc,0xe4e650486d3820,0x943b798cb03d,0x8536d49fbfe289d,0xe4e8d6e8dab43e,0xe4e8dd62707e5e,0x6f37b09fe947,0xe4e8d6e8d81319,0x6f327123e741,0x6f327117309f,0xe4e8d6e8d81317,0x96c219f78b34,0x6f3139e8d6b0,0x360382a0ba,0x6f383c351c37,0x3606ea3796,0x40b614ab0c392,0x6f3137194380,0xe4e650486d2fe7,0x6f311ced49f4,0x943b798ca801,0x8536d48c1e23ae2,0x40b614ab13eb0,0x360381b60c,0x3e2661b59720689d,0x8536d48c6801895,0x17cc9836d769957c,0x8536d48c1e1c79e,0x40b614ab0cb6c,0x8536d48c1e1c79f,0x40b614aa414ca,0x8536d48c1e1c79c,0x40b7348dfa5b7,0x8536d48c1e1c7b2,0x6f3137077e40,0x6f311cec8036,0x943b798bde43,0x6f3137187b39,0x6f3137187a9c,0x6f3137187a00,0x6f31371879c3,0x36038587e6,0x6f31371879c0,0x4801c118d3,0x6f3137077e5d,0xe4e650486c6835,0x943b798be052,0x6f311cec82a9,0x6f311cec829d,0x6f311cec829f,0x3164c9f8e61,0x6f311cec8242,0x47e7952155,0xe4e650486c6244,0x6f3137d2dff2,0xe4e650486c621a,0x6f311cec7c27,0x3603748c35,0x6f35082890f5,0x943b798bda61,0x943b7b00c35f,0x943b798bdab2,0x943d1c3a7b53,0x943b798bda37,0x47e7951b3a,0x9c16fca1e080,0x3605ac61a6,0x9405905cc764,0x6f313fa31cbf,0x6f313fa759a0,0x3605ac5fa0,0x6f313703498f,0xe4e6503fc4088a,0x943b70e380a7,0x6f31144422cb,0x6f31144422f4,0x3164c9f8c56,0x6f3114442297,0x47deecc1aa,0x6f3137034971,0x3603705790,0x943b70e37a90,0x943b70e37a8c,0x47deecbb8f,0x11799ec0457fda,0xe4e65048579caf,0x943b797714cc,0xe4e650485737e6,0xe4e6504a36028e,0x131266f0b542901,0x1312672e4f7860d,0x9c16e271b45d,0x11799ec038c732,0xe4e61a5f41f107,0x940590616924,0xe4e61a5f424150,0x94059061b96d,0x6f3122126306,0x94059061bd8b,0x65ae7bc760f6c,0x316555065c1,0xe4e61a5f418603,0xe4e61a5f418611,0x6f311cd751f3,0x6f311eb61c9b,0x94059060fe20,0x94059060fe2e,0x94096a045b3a,0x94059060fea5,0x9763a15b8ada,0xe4ee61ac09175b,0xe4e650485756c7,0x6f311cd770d4,0xe4e65048576067,0x6f3138410cd5,0x360381d2d9,0xe4e65048576000,0xe4ee61ac091771,0x360c2dd5b0,0x6f313707745b,0xe4e6504a3a3f6c,0xe4e61e419e3031,0x6f313707747f,0x131266f0b47a10c,0x943dff08b56c,0x4802e9abd2,0x131266f0b47a0a5,0x141c23b467f5826,0x9c4cdd288f78,0x943b7b557abe,0x131266f0b47976c,0x940590546c99,0x85392530450f372,0x4801ad79db,0x47e781fde1,0x59dd03846b,0x943b7977ff7a,0x47eb1ff0d5,0x943b7b59b789,0x940972bda84e,0x943b79784996]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelNA s15_T 7 s15_d_7_5 := levelStepA_fast (nl := 2492) (nx := s15_x_6) (decHints s15_P 2989 [0x9622c4a39224922eb39229a29a299239,0x927bc29a17bc59ac7c19eb39299796b4,0xc99f9992d793237bc32d0bcbc7c19ea5,0x92d63d63d99fb30957bc9947bc379cc7,0x2b59cc88c63ddc7c63d0b7c86bca992d,0xec7c96bc132d87bc277bc1267bc63d9b,0x1d499b1a7bc4997bc1569cf0bcc59c49,0xd1b7c954cf93c32d32d23d23d85bcd90,0x72a0ba9a2992923d67bcf9223dfc7c23,0xc722c1a37bc6b02a1a722c291ab7bc49,0xad9f9c7bcd9f91d7c89b9049d7bc0c7b,0x9999293b7c891a4292d7ca54c80d21d6,0xc291a1a722c1a2a29bae7bc2ac0d2a4a,0x8bc44d7c892abb4a99094f7bc722c47b,0x1aa6bc8b8989f4df4deb35d7c89ba2a0,0x991ad59ce88cf4d6d7cf4d4b7c4a9929,0x18bcba28bca9ba42d1a18bcf4d57bc1a,0xca9969c41bce59cf88c7d7cb6bca921d,0xdf21d21d72d72d8d980df7bcd96a838b,0x94972d67bcf91a72d8d7c72d5b7c66f3,0x16deb9978bc9a68bc2db621bc658bc6f,0x905a16d16d9b77bc6011bc6f916d00b7,0x58bc6a69ce1d31bc1aad7c088bc9a195,0xb34b0e1a994b29069c49bd7cd6bc6549,0xdcd7c71d7b7c4a99c6bc6898971d71de,0xdd7c098bc54071d71d87bc1af59c4971,0xb68b7c5f9f9b8bc6ed7ca8bc16d549f9,0xbc6f940d16de8bc80dd8bc49c8bc01dd,0x49f9822c0e4916d8b97bc616d2b16df8,0x9bc822c494919bc80d494909bc4949f9,0x7c01d514901d15a822c48bc49db60492,0xd59bcd949bc2e7c4939bc3b56f95a1e,0x80d69bcd93e7ca9f80d5a5bcd940df98,0x75f5571d71d1d949f8bc6e69c71d79bc,0x6f971da7bc1a18bc71d4e7c71d9b7c49,0xe8b39eb99799eb99221e05e7c4989bc5,0x9891bc87ac0eea2ea2ea2e099bc922c0,0xc0d2e998b9bca22ca9bcea397a22ceb9,0x9bcb30c993990990bba0bbaa9bc99c0d,0xbc49f9b1bc01db9bc4940d99e9bc490d,0x6b8001df949f940d40df9f999bcf98f9,0x9220201e2029a2229a1e2c30cd9bc01d,0x22c2abc226b49494ae0d7221abc2a224,0xc22c4a2590499a29a29a2229a022049b,0x4a2abc4ad22c4ad22c0bba4a994a4a49,0xdcb9ce22c49f91e493abcd22c4a8090,0x9929a21e0e22c3abc49491049e22c498,0xaea4abc24a2e049f22c992229499a272,0xa5abc7b7032c00d97ac1a9997ac991a9,0xac9929925abc2f0df0d1e286abc032c1,0x7ac6abc4940d7b4908abc260c99320a7,0x80df980df940d40df9f949f980d49f9b,0x1d22a1aaabc1a9abc360c80d8abcd980,0x2a04907b499a2aabc132ccb02a2a02af,0xa29a2229a249132c49babc4944974949,0xccabc0b018ac49f0dc6fd7acc6f99229,0xa232c4a99232ccb09b2990dabcc6f37b,0xc49fabc1aeabc232c1acabc402ababc2,0x901ddb9cd6f80df94980bbc28ac49e7a,0xa2729a22e0d6fc7bc8dabc6a040dd6f4,0xa2729a26e049332c4a22049ea2729a29,0xc73bbc4a2bbc208749f1bcf7ac4a74a9,0x7432c2a497432c9a24922e04bbc49332,0x492724926e06bbc432c2a2a5bbc01a49,0x432c78bbc2a7bbc2087497b2a497432c,0x222649532cbbbc49049abbc0009bbc49,0xccbbc1200e4922f0df0d220b5bbc22ea,0xa99dbbc1aba0bbac0deb994a99049280,0xba0380cbbbcbabac0dc0dbaba3bbc4ab,0x494bbc0e49a11c2e49ebbc380ccbbca9,0x1cebbcdb6490f940d40d49491b6bbc49,0x3d0cbc9922bc53dabbc253dfbbc31da1,0xd253d53d29abc22283cbc53d81cbc0e5,0xd53d32bc08ac9953d99ea2eaea299253,0xc99fbbc86cbc53d53d5cbc99ea239253,0x92b9d28acbc9a9a229a8cbc7b0cbc8cb,0xdcbcb9dccbcb9d0f0db9d18ac9942bc4,0xc99bbbcbac9d992aecbceb0e992a77bc,0x28bcfcbcc9dccbcc9d0c0dc9d4a1b2cb,0x1de7d0f91dbc49052bc6cbc4900dbc49,0xbdcbce7d040de7d28ac80d492b3cbc0,0x4a4b99ea9a3dbc04cbc02dbc4916de7d,0xea399ae2bc494a9a2ea632cea79a4dbc,0x963d4a99994a994a994a2e7b49632c4a,0xd4901d4901d3e495dbc63d324a994a9,0x4a2223d5dbc124901d4901d23d4901d4,0xc4a59024929a9a22492f0df0d226dbc,0x9732c9a4b9927b4999f0d997dbc249c4,0x9a9dbc4a4b998dbc249732c8b39997b4,0x2c4a39ea9a03bc494a632cea29a9af0d,0x3d9963dcabc1e7b499963d99227b4963,0x9963d99bdbc9999adbc63d39958ac996,0xbcbbc0e63d994a994a994addbc99cdbc,0x9a8edbc63d63d363d1a99ea9963d63de,0x49dcbc4923d0e4923d490ebc7b494922,0xebc494923dedbc14923d4923bc4968ac,0xbc01d4901d4901d494923d4982ebc491,0xd23d3badbc123d40d49ea492e23d3b8a,0x4949994a832c74900d1a499a24ebc023,0x88ac80d80d49eb99992a49832c1a4929,0xbc80d40d72d4901d80df95ebc80d490b,0xa9972dadbcd99972d80ddc9c80d72dea,0xa1a2a1a997ebcbac0dc0dbaba6ebc4ab,0xe994a994a994a998ebc170cbdbc401ab,0x99aebcba9ebc932c993b299932c99eb0,0xc832ccdbc291a2a4a832c1a99c0d2a4a,0x994a994a99991afbdbbc0ef4d4a99beb,0xbcf4df4dddbc99291a991a1af4df4d99,0xd72d4a99888cba9942d2a53bc1a998ce,0xd53acae9cfbebbc72d8cebc80dbebcc0,0x8febc80d93bceebc72dedbca94972d72,0xd9bc80d72d80d9ebc80d8ebc72d72d88,0xd72d72d8b5dbc3a0b40d80d1a3e72d4b,0x9a4aa32c9a0e9bc63bc493fbc49e7d40,0x4aea5b5973bc494a29a7a32c9a1a990e,0xe1d4998ac71d98ac4949e1d40d49a32c,0xc71d0e491dbc4971d4971d4a7b493fbc,0xe71d4a9900d1e1a0e991a9971ddb6ceb,0xbc99291a1a9971d494a994a990dbc490,0x7b32c0e499a2b32c49071d4971d71d0e,0xdf9f94fbcf949f949b32c1a2a4947b49,0xc0ccb1ebc80f9f9bc0c5fbcf94940d40,0x4949c32c496fbc80d0e49c32c49f949b,0x32c2e4901d4901d49f9c32c0fbc49db6,0x2c49f9f9bc1e49d32c1fbcdb624901dd,0xbc49db6db49a32c497fbc80d49fb9ca3,0xd4940d40d80d80d4901d8fbcf9a32c2f,0xebc69980d71d80d4980d71d0bbc80d80,0x5fbc71d71d80d4980d9fbc80d71d80d2,0xa49debc80d491e71d490abc4971d0e49,0xb32c49f980d494971d71d3ebcdb671d1,0x9445959b32c495ebcdb64949b32c4949,0x94dbc07bc66291e42e5945966196e7c1,0xd9d98d981ed98d9d9a9a966191944595,0x11923597b392e5918d5dbc138d97e7c8,0x1923959591193228b11119afbc192339,0x9096e5911909220111b19bfbc192eb31,0x9dbc27bc59ab191911e091119ae7c190,0x7c7933cfbc1197937939591119190909,0xd9d91793379dfbce32c337bc4b7979ce,0xde7c83f1ed918dd9dfbc9b88d918c8ac,0xc1e3efbc7992d793318dadbcd9318dd9,0x2d7900cc7933ffbce32c47bc29379fe7,0x7c511c5e3a9f32ccdbc293790f7c3339,0xdbc57bc291e3511ca933169ca9511c1f,0x20cc3eb3f7d3ba93310cca9511c511cd,0xa9269ca92f7cd9a910cc8d9a9a918da9,0xa940ccd98d944bc30cc18dedbca9118d,0xf7c18dd98d98d918dd9ffbcd9d9a918d,0xcc5918d18dfdbc67bc3ad91d93a918d3,0x9d1469c15f7c1469c19042c793393950,0x28d6f7c28d3e316e31042c20cc77bc6b,0x9b160cc11128d28d0ebc87bc293331e1,0xcc97bc6196bc8f7c11132d042c70ccd9,0x64cd91e132d32dd9d980ccd911042c40,0x990ccd91128dd92ebc63d928dd99f7c3,0xbc613110ccd928daf7c28d7e128d28dd,0xb3979b1d029098cdf7c428d28d3ebca7,0x4cfbcb7bcca8a0cc142c142c40294447,0xa15a3a66a6ac0cc6296495bcc0cc142c,0x2c3adfbcc7bc6a293aef7c6ad956af96,0x6ad951dd96ad0cc42932944cb0929424,0x7ca9f0cc14da93a8d9a9e0cc8d9d966a,0x1d44b1d342ca9a95ebc64a9342c8d9ff,0x2c142ceb379ba29198c208c29b1d294b,0x94a94821cc142cefbce7bc489801cc14,0x9308c6a3ad921d6a8d96aa96a3a21cca,0xa8d9d951dd94094242cffbcf7bc3a6a2,0xebcbbd929408c6ad9d96a51dd951dd96,0x941cc542cbaeb3a9bab1d2944442cd99,0x99ba9abd951cc542c00ccbaba0ba298,0x42ca9bebc6a929608c21da98d951cc1b,0x8d9669ca9708c448b89dcfeb3a961cc6,0xaa9dcf8d9a971cc6dcfa9cebc3adcfa9,0xa3ad9d98d9d93adcf808cdcf8d9414d3,0x9a96d9dcfdcf10ccd9debc18bc9b8d93,0x81cc3294a971cca994bc0d1ca93aa98d,0xc9d869ca9b08c61ccba869c893ed0909,0xb330ea9baa9294a943ed3ed20cc28bc6,0x6aa9742ca9a9ba00e8b8991cc742c1be,0x6a3a6a51dd9a921d6ab1cca96ad9a1cc,0x9d96a842c30cceebc3a43ac08c3a6aa9,0xcf08ce1cca9a4bc21d3edd1cca9c1ccd,0x6a742ce1cca9a93ed40cc38bc63edb6b,0x12cc742ca9a902ccd9a9018cd9f1cca9,0xcd9d90e8d980ed9742ca9a948bc6a9a9,0xd9a9c4bc51da9942cd91fbc63d9d9118,0x609a9a42c218ca932cc8d922cca951d8,0x944d5bf966a444d42cca42ca9a92fbc,0xc6b69c89509091393f29e8ac5842cccb,0x5158bc61ccc6bcb69c6618c6e8ac562c,0x1c69c1718c1c69c19b42c72cc09117d6,0x18c19090959591b42c81cc168bce6bc1,0x9595978bcf5bc191911e094e5911198,0x55110ca0872cc82cc0962f5111191909,0x290e7bcb66abd0cc1100552e6113e066,0x88bcf6bc65909619a18c595908bca194,0x8acf9692cc66bf96b044d52cc6190959,0x297b39e9d68a2ccd69c693f62ccf8acf,0xc2cc51d16541abd7bc46e18c4029ca54,0x42cc1cc1c8bc1d2cc1828c11136fb42c,0x136f51d2e136f928cb42ca64c51d8e1b,0x2cc51d51b42c36fd1cc51d110bb8bc59,0x2cc42c15aa28cf960a3c644d80bc2cce,0xc1680666f951c42c6a6a70cce8bc45c4,0x13cc551e17edd958f2ccd9144dd95e1c,0x3cc6f9d2cc51f8bc671ccd6bcb28c665,0xd909bc1b11cb6555c28c53bd93e16e62,0xd9296115d28c51155113bd96e65502cc,0xf91a3c1155115d1d56e6551119bcf93a,0x6ad91e12e612cce0cc1129bcf9550611,0x7e6532cc139bc33cc592c9c5f28c1155,0xd97fbc49bc29611555115038c5113ad9,0xb15a6bf93bd93bd93a644d03cc55113a,0x2c3a80ccf9f9293a543ccd42cf9f9661,0x63ccd953cc538cd967ed13cc0e3ad9d4,0x2c90cc93cc79bc293a583ccd42c73cc1,0xcc189bca3cc4738c6a556ad9111e6d4,0x5f]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := ((s15_d_7_0 ++ (s15_d_7_1 ++ s15_d_7_2)) ++ (s15_d_7_3 ++ (s15_d_7_4 ++ s15_d_7_5)))
theorem s15_l_7 : LevelNA s15_T 7 s15_d_7 := (LevelNA_append (LevelNA_append s15_l_7_0 (LevelNA_append s15_l_7_1 s15_l_7_2)) (LevelNA_append s15_l_7_3 (LevelNA_append s15_l_7_4 s15_l_7_5)))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 1386 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := decSt W_tab 527 [0x6f34854cb12f,0x713c1c01469a2,0x6f31378f0fdf,0xe4e793a5afb144,0x6f431259876c,0xe4e65048574a61,0x50e4051cb552070,0x22ac40e361d26,0x2ad656fa3a90b68,0x14cf1a37aa4a9,0xe4e65048574637,0x6f31370796b2,0x6f311cd76049,0xe4e65048574639,0x943b7976be56,0x6f4429881dc8,0x6f31378f5e08,0x6f32352a4ab5,0x360498ec85,0x6f42e6cbd0a9,0x6f442ac5f5bc,0x360d6bacfa,0x6f313a7072cb,0x4bd1a17a3c7c86,0x2ad656fa430a986,0x14cf1a40242c7,0x6f31378f11e2,0x6f31378f0fd7,0x6f313707752e,0x6f323405e00b,0x943c90a53e18,0x6f313ab003fa,0x67fe0239fe866,0x6f31d40f4d14,0x6f4312598773,0xe4e65048574a68,0x50e4051cb552077,0x14cf1a37aa4b0,0xe4e650485754a0,0x6f313707a51b,0x6f313703683e,0xe4e650485754a2,0x943b7976ccbf,0x70866fb20907,0xe4e793a5afb146,0xe4e793a5afeef5,0x6f31d41c4161,0x3603817636,0xe4e793a5afff6d,0x4760999de7ead1d,0x14cf1a3d3a51c,0x7087411e8e1b,0x36dd9a5a1a,0xe4e796e2824856,0x6f3473da0ad1,0xa1c223578101d,0x6f31d41c05b3,0xe4e793a5afb13c,0x6f31d41c03a8,0x6f31d40f4d06,0x6f313707741c,0xe4e793a5afb13a,0x957ed6cf2957,0x6f4312598789,0x6f44e0bbf0a3,0x6f431259879a,0x715df1ccee13,0x6f431259877e,0x57d155a80a0c0,0x6f431259a224,0x274b4e51cfa45,0x6f4312dcda46,0x71dba85c9e5a,0x6f4312fa846d,0x22ac416e2b9a7,0x6f44e97543d2,0x14cf1ac33f7cd,0xa1bbc8a12e,0x6f4312598768,0x360c2dd50d,0x6f4312598760,0x360c2de15f,0x6f4312598764,0x360c29a482,0x6f4312598765,0x35f1fdaaf6,0x6f4312598762,0x59dd022675,0x6f3139c6efa3,0xe4e7db7bb8a84a,0x6f31f6f499cb,0x6f31f701526a,0x3603de75d9,0x50e4051cb552072,0x274c6da9f3813,0x274b4dc705fd5,0xe4e65048da8285,0x2ad656fa3a90b6a,0x14cf1a37aa4ab,0x6f313707740b,0xe4e65048574a55,0x6f3137079ad0,0x6f3137035df3,0xe4e65048574a5a,0x6f311cd76467]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelNA s15_T 8 s15_d_8_0 := levelStepA_fast (nl := 1386) (nx := s15_x_7) (decHints s15_P 4442 [0x434be398f3daa24d1a1c294344343939,0xa1caa1e439398b5daa1a1c4464ca432e,0xd03d8845d146d84d46d35d33939815d1,0xa2e46d141cd29388896d346d38e39004,0x6e05e3988c6d146d46da4d339398a6dc,0xc19e6d31e0391b19184ad31934e078d3,0x39039388d00300035d37b3429f6d1e42,0xd23cdf42c033030102cdf42c07937fd0,0xde94cd7a284d7a7a224d7a7a2ca38d38,0xa8de998d7a27a7a2086ad0e97a008807,0xd181dcb6398827de97a217d08b8d7a28,0x2b1305f5913945d181d6581df3d81d03,0xd181d1181d107ad052c6b88d101917cd,0x398cd212e004d65264d21052c37d19a,0x5d152c9cd20209fd0152c152c03c8d00,0x31930593b8cd11998d252c7fd35e3907,0xc19e8d38bcd3939ab191915933888bad,0x339896d367b344329293f8d5967d1252,0x3398bad33da330c5da8d79334ad44339,0xada37919de4f3309d319e4f337937b39,0xe4f6cde4f15ad1479da383addada635d,0x379e4fe4f11da3847dda131379fbc8d1,0x939059590ccd7997d1e4fabda3887dda,0x99000a6d272b5d2a7d038d19000b07b3,0xd229d73dbfd227bbcd209ad017d73d00,0x74d99ea215f073d73d039d05920059a3,0x7dea273d299ea2b6deaea2e0d73d73d2,0x9d99ea2ea239073d73d2b09d9973d995,0x3e6d3a4d3337bae3293438d7d73d73d4,0x93d41cd41ce8d1e32b37dd41c27dd41c,0xcd616393918dcdd41cd41c332bbfd333,0x5a661505d15d5a1905d13317b393910f,0x5d197d119d167d1115a75d1b4d11c6d1,0x59dd919b11ead615a5a05ddcd1d7d5a0,0xd05d3cdd91f6d150e05d25d0e9b105d1,0x3b29d5a5a39105d05d105d15a5a05d65,0xe07a0876970a19dfd205d05decdd99b1,0x78ffd0a0025f000efd3b00190dd21921,0x352c230e39fad692dd0a001dd190000f,0x3193159159119590bd3134e3911190dd,0x590011352c193dd317b39391bd219111,0x45f19001eb3eb359159ab190e594e0,0x6b078d311191900eb359590019190010,0xe29590bd359452c3296b010efd452c29,0xe030f1452c19292920f5910f01914dd1,0x59590019190060ca040f19002e43e596,0x9095911eab19594e059001119190044,0x19195959001090900100045f09001919,0x15909ab19010090ca552c07a11090900,0xd0965f1955f592bd0850f09191190959,0x9597bcb6006025f5009390660170f15d,0xe619092b6663df46629659596ab19590,0xab190e597e0665192f2c096615975f02,0xa03f2c01901919006b06b011e0959159,0xfffdb9eb34ad001119190909595900c,0x9440929cb097b3985f39091e5d090908,0xe5deb3e5d09040890f090960950fe5d0,0xf11b935fe5d15ad1b0f1e5d0e09a0f19,0x960fe5d1109c0f109091109e5d1b9a5,0x9109b5fb9e5de5d1140984df11109611,0x52c29a24e0391e039086dd11e5de5d10,0x75f0002bd652c1e010fcb009a1bd276,0x8dd4a00c5f23987652c4ba0f4a7652c0,0x7b39397b0e397b1e397b393bd49652c7,0x955f191e5920f3595911191dd19eb339,0x35959c5f2391b19191eb3eb3595910e5,0xaca1e0403c4006b059003900111919eb,0x1911e0959159ab190e595e059001000c,0xf094eb33309111919090959590039019,0x3baa9f4f2ddf4f3e6d3eb3eb309293d5,0xf09092f2c0e095ddf4f0e093dd309f4f,0x5e19dda9f4ff4f0eeb38dd6b393f4ff4,0x111951c111f9fad951cf951d1f6d3e16,0x3bdf9391951c51d1170f951c1e130f3a,0x929395935959359951c951c9dd51d1e1,0x7b392e2959359593591e8b1119add192,0x9291e598d0f191911e295959659ca593,0x888f0f89e5f752cbdd29cbeb31119192,0xdf2e29590939309eb3eb30e6b04bd70d,0xa89752c752c89752c752ca0d6df1e296,0xdd4e2988811f752c892929313c387dfc,0x292989852c3e0eb3eb30813c035e0b,0x7a89ca952c952c89831f852c890021f3,0xb000e9889df8a80ae9e5f8a8a89adde9,0xf0871f8a8961f8a80ae9e98a890841f3,0x81d70d5bdd0d29629826f8a8991fe916,0x89a52ccdf4b1fcbeb38f0fd0d65d0d1,0x88d23cd0dc1fd0dddf051fa52c41fd0d,0x9d032ddf1e04bd65271c1269da52cd0d,0x71cb1dcdd0b1d06bd0271c271c000297,0x61fb52ceb36df0e2950e8b10e6b0d1f2,0x89b52c48fdf3309eb3eb3042b3bc1f89,0x6f4856fb52c89a33c38833c29294b52c,0xb71ad0f2e33c08989004296b00904406,0xa76f1a833c20e23c016f83d2e0997dfd,0x43c083d83d04cb004a04f1d1af1f83d1,0x1a998df1a1a99e0d1a1a99e0f99ea991,0x996b083d83de1f1a991a994a994a9999,0x199e3393593802f83d83d1a997bd991a,0xc1e32bedfe90c91fe90c321f3313c333,0xfe90ce90c331b76f33293e90ce90ca33,0x89f9d429293aeb30b6f63a629293a896,0xdd93a2b8b26f3a3b811f3a66d953a15a,0x3ad9f9d3a0b02f3af9df9d856f3ad951,0x1d9bbd9f9df9d3a3ad951dd98843c63a,0x3ad9f9da1ff9d3a06f3a51dd953a3ad9,0xad9a6fd92bf1f3ad9293a3ad951dd9d9,0xa0c92003b1e87b43c7ddd4b72f9df9d3,0xd2000ed700e6f0fddc98aedd20012f07,0x88d891df44f6fcbeb38353c0022f8af5,0x602ed1df01ed1df0653c081d000d0d0,0x2f37b346b040006b006d1df0889d042f,0x43300063c0f53c0ad04307f373000445,0x1e40ad4263c373442e041e0163c0ad0,0x44563c30870ad00463c000363c0ad0,0x390653c012f0ad0813c33939862f0ad7,0xda63c4393982f00ad0ad72f4340ad33e,0x7b33003393394433b233203827f0ad0a,0x22619e63cc52c879347f37b39339356d,0xf39067f0957fedd3097fd92fc52c2333,0xd52c9bd42988bd090947f3d52c7b3907,0x977f09d52c0590873c098b2f619573c,0xb91edaafdd581cb96b094edd52c87f09,0x581c2e488bd79aa794472f4da44497f4,0xc2fb94581c4aa581c4434d2e461e4a7f,0xc872442e041e0448d2f581caa445ed79,0x383c87283c1e456d49bd200363c0f53,0xca56d03b02cd8b7f00583c744483c21e,0x8bba7f48a456d5be63c8883c43b02ed0,0xc0063ceb3006b0408888f83c488c83c0,0x383c981c089981c444981c4446b0463,0xf56b0660d0d01693c981c0593c4e7f2e,0x4464534d6442966611596cb6410060e6,0x272447e0665566f2f411793c0662b1e6,0x3c0091c87091c1e4091c400390390b2f,0x6b1e06b2e0803f091c744abd200ca099,0x2adb7c81c1a77f2720082f0ea02a22e0,0xf26b87c81c00793c000c83cc81c00c2f,0x59095946b0098f93cc81c700e93c1a08,0xb359097b3933933233eb33eb30939039,0x33091a3c0cd2322119c7f0cd8793eb3e,0xd2f5d0cd321f33eb30939382a3c59eb3,0x192e83c0cd483c0cd5ed793790cd3289,0xcd5a3c218f308f22930cd0cdabd21e7f,0xfe52ceb31e2942943e2942986a3c0cd0,0x3ce52c44eb3eb344a63c434ba99d8922,0x4418f3e93cba292989e52c44f2f444f8,0xa1e0400aa3c59003906b00828fe52c89,0xe4f52c487f272443e041e0ba3c000cac,0xb3088ca3cf52c7445a3c2006b87f52c1,0x353c3a31f8943d0068858f42929fa3ce,0x3d3b8d2f6a3a43dab92f13b62f6bf97b,0xb5bf93c43d43d803ff966693c5293c4,0x43d6f987b3c6a43f3a8cbdf933f43d2b,0xa163c6a3af932f43d3a06f3af93cd43d,0x9d7f43de2f0e43d3a43d43d1f93b17f5,0x43d43d38ff9bbd3a4b80a3cf92943d5f,0xcb3ce97abb3c7aab3c7a7a29b3c7a7a2,0xc3ce90c3c7a27a7a22fb3c2e9dfd2288,0xbb3c7a886c3ce97a25c3c283c3c7a281,0x70a05bca7194cd7aac3c7699c3c70a7a,0xc3c19dc3c8acc3c0a19bc3c7a197a769,0xc194d3c73d3c781d3c0a88f19fc3c69e,0x99d3ce97a898d3c697d3c0a6d3c195d3,0xa80ae98cd3c8abd3c8a0ae9ad3c8a8a8,0x3c8a890e3c8a80ae9e98a898ed3cddd8,0x3c8a9c3c7cb3c86e3c8a8998fe98881e,0x4b7ae3c87ca779df4b707d788e3c8abd,0x80f3cc98a8ee3cec3c78ce3c7abe3cc9,0x5889f3c78f3c8a885f3c74f3c73f3c78,0xc8abcd3c69db3c888df3c8a5cf3c697a,0x4c56956988d8f5b43cadf698fd88104,0xac3c7eb3c114c58809f698888904c587,0x63f87ca77819f7bdf75cd88104c7dd3c,0x4c7d14c73f3c78a888914c88f77a8888,0x3c69fb3cca062c062c5524c7888888e1,0x86ad888724c8a5624c697a5819f5abed,0x134c5888d24c5695698b24c000841f0,0xc3e878d8f7fd3c7259f588334c69234c,0x4c7003b088934c007a0834c2734c2b24,0xa2344c7a244c7a7a8900888869f200c3,0x4c28a8927a2027a89cb604c8a8a897a7,0x44c8a897a7a28a7a7a8444c0e7a892c2,0xc9e9197a8a44c8a897a27a89944c2886,0xd44ce9c9e9197a514c69ec3c19c44ce9,0x44ce9e44cc9e9197a8a7a7a734c69019,0x599f69754c19e9de96ed19888873f19f,0x614c5ee3ce9bc3c7a2a54c7a954c7a7a,0x4c1e7a28b54c0e7a5252e90dd22027a5,0xa464c5364ce97a27a5b9f2888e54c5d5,0xd7a88f198564c714c69fe3c0a190c3c7,0xa7a197a019888764c834c69edd0a1998,0x19888f64c73f198a0a888b64c0ad54c7,0xc8a8a80ae9674c19574c69474c0a374c,0x9934c58a8908a8a80ae9914c58a89774,0x4ce98888974c8a8a0a8e989874ce97a8,0xf3cc90e3c8aeb1c3ce9f58a898a89e7,0xc961f8affda8d3f3cc98084ca14c704c,0xbe44cc9644c3b0c9888284cbbd24cfdd,0x88eb974c8a8a73fc98784c7a684c8bbe,0xcb14c804ceb2c3c294cc988f84c8a888,0x8894c8cb83f88594cbb39f35f6cd8394,0x4c4b785a4c7a7cacae0d788888888888,0xa04c4f3c78cb3d3c783c3c889a4c787a,0xb9bdbdb8b744c7f24c771f7b8dd14c78,0x882b4ccae0de0d88888ca4ce0d7b94cd,0xb9bdbdb8babab034c0ed81f00f8ad888,0xcaca00888888b4ce0de0dcae0dc94cd,0xd87e8f73e3c720c4c0005af000eb4c00,0x3fdb9b174c289f200234c00016f00017,0x7c4c07af0cae0de0d88881c4c2e0d7c,0xb9bebcb9b944cfbf8ffbebdb5c3c8c4c,0x97a2fc4c19888889c4ce0de0dca01afd,0x5d3c197a27a21d4c197a28a19020d4c1,0xd197a22692e91dd197a2f14c696f3ce9,0xce99c4c2abbbd3fd84ce9374c197a26e,0x8f7a7d4c7a6d4c7a5d4c7a83d4c692d4,0xa4cebe74c8b334cf5d91f024c09f53f9,0xa8a89cd4c8a888cb7b6babda4cca33d0,0xa80ae98a89ed4c8a8a897ae9089dd4c8,0xb434c22f8a8a80ae9124cf04c8f3c8a8,0xb6babea4cf84c8a8a80ae9e9de98a898,0xc8a4e4c8a3e4c8a2e4c8a885b8d4ce97,0x364c8b49f2dd27d224c014cfb6c3c5e4,0x8ae4c5888bb5b4b7b6babfa4ccae2dfb,0xc697c3c1f4c50f4c8a88de4c57a69058,0x59f5353c26f69b4d8324c114c5a8f6e3,0xabcb8eb8fbe9f5574c69464c5697b88b,0xcdbeb78f88888888ab5b3bad4c697b6b,0xab1b4ccad1dbbb44c32fa1ffad65dbf3,0x909395903d595905f595b3b6b3b7b6b,0x90e59295959659ab190e591619624c19,0x1e598bf4c9b6109609093959659caab1,0x4c724c05bdf6fb1f51e6161619190909,0x1e65804f1aaf66655665518f3f1116df,0x1505c16405c65824c5f6f305c1156661,0xcdf417966558805c118605c4e6556611,0x439444b05c414f65924c34d29470d444,0x29464ca434d444644434d41617959439,0x15c17cdf05c634d51e4e05c18c05c56,0xa0d46434d16134d488115c65a24c34d4,0x4f6616815c634d5715c4615c18415c56,0xa15c6915c601160b24c500ddf01565b1,0x5bdf4c616065c15c1060b15c05560d0d,0xf100d15c62e05162c0012124e05162c6,0x60125c6665501661e14e600162c58824,0xd139cb6525c066558325c11660225c56,0xd81d081d191b05c41297b39391625c81,0xd181d11725c181d65581d81d12c24cd0,0x6446292960961262cd0d181d825c11d0,0x5518925c1e105bd6915cd24c1edc1f89,0xf51156661666d25c65c25c1b25c65566,0x5c6655661caf1166118e25c6a15c6539,0x6292966596cb682d668335c665511813,0x16d15c665134c542fd23c110662b6564,0x1d935c066558735c118535c4e655661e,0x4b605c1abf4c2935c0005500a35c0103,0x2b135c1e0234cb2d00e23c09ad7b2d6b,0x2db2d0045c0490f35c31d8d35cb2d84b,0x96b4b5baaf1a49cf4c49ea498e35c00b,0xc49b2db2d0e49b2d49825ce0db2db2d4,0xb2db2d88145c49635cdb60b2d495bb25,0xedf191116be05c1136e1391591445c49,0x63e10a0c0a0c124f10a0c334c0a0c89d,0x5c29d0d29464110a0c0a0c82b4bdaf11,0x95d4404f299b1beb3d0d6595d181d074,0xca995dd0da9d0d2bf15c434c99dd0d89,0x5c29945c29d0d4a9845c95d1b9b9bc25,0x9a93a9c45cd0da9d0d95da9b45cd0da4,0xb2bc15c95d49f95da937d8995d95d1b0,0xd645ca95b2b835ca96d0d95d1ea995d2,0xeafa995d95]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := decSt W_tab 527 [0x943b7976c274,0x50e4051cb556030,0x50e40530e2adedc,0x50e4051cb556e99,0x4780f1ce6d30731,0x50e4051cb5623c1,0x50e4051cc39f9e4,0x2af6af34911f76b,0x14ded07e92dc8,0x50e4051cdcc9163,0x274b55f4c3f83,0x36865d1a44,0x274b4dc705fc7,0x50e4051cb552068,0x274b4dc705dbc,0x50e4051cb552069,0x274b4dc63a71a,0x50e4051cb552066,0x274c6da9f3807,0x6f31370773f1,0x6f3138ea91ef,0x3777fae3c41eb,0x1af27304b58,0x14cf1a37ae469,0xe4e65048da8277,0x6f313707b384,0xe4e65048da8279,0x943b79f9fa96,0x6f313707740e,0x14cf1a42429cf,0x6f35d0cf0a29,0x145d06ce8c0606,0xe4e8e8de5a468b,0x6f3279dd3230,0x6f3279dd3025,0x6f3279d07983,0x6f3137077473,0x96d40f79beaa,0x6f3139f9ca2f,0x6f33b3ece4c7,0x3604b696ac,0x22ac40e366b4f,0x2ad656fa3a95991,0x14cf1a37af2d2,0xe4e65048f82c9e,0x6f313707c1ed,0x6f311d7846b0,0x943b7a17a4bd,0x4760999416a1b3d,0x6f31370773ce,0x2af21027ad7b6cd,0x14dc925a24256,0x14dc91ce4b246,0xa22481032d,0x4760999416a1b22,0x22ac40e361f29,0x22ac40e361d1e,0x22ac40e29667c,0x22ad60c64f769,0x6f31370773f6,0x6f37a7e69613,0x6f38bf10fbf3,0x14cf1a45f7e1d,0xe4e6521f72ec03,0x6f3137ec4d38,0x6f3137ec4b2d,0x943d50926422,0x2ad656fa3a90b62,0x6f31370773b9,0x2ad656fa3a9240b,0x14cf1a38773ef,0x3603815128,0x2ad656fa3a90b5c,0x14cf1a3875d4f,0x2ad656fa3a90b60,0x14cf1a3875b44,0x14cf1a37aa4a2,0x2ad656fa3a90b5e,0x14d03a1b6358f,0x6f31370773bd,0x14cf1a37aa4a3,0xa1c8dedc7f293,0x14cf1a37abd4c,0xa1bbd1339e,0x145d7286dbe87c,0x14cf1a37aa49d,0xa1bbd11cfe,0x14cf1a37aa4a1,0xa1bbd11af3,0x14cf1a37aa49f,0xa1c481f45e,0x14cf1a37aa4a7,0x36037481e0,0xe4e652399ee590,0x6f3137f903d6,0xe4e8d6e8d808ca,0x6f327123defc,0x6f3137077419]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelNA s15_T 8 s15_d_8_1 := levelStepA_fast (nl := 1386) (nx := s15_x_7) (decHints s15_P 4341 [0x6d69d1156667bf05c1e617e60666066,0x202553b845c115bd35c1e6551e1559f5,0x3922b1d1002392398e45c26e3d52211e,0x19155c2362c362c43b229fafb1d7b392,0x39b1d111734c0355c2255c362cb1d222,0x62c100593555c31455c611462c48b17b,0xe62106a55c1462c10bf1855c198655c4,0xd55c2562366117bcb612e3d5668b55c1,0xc0065c1f55c61834c8cd265e55c16219,0x11b1db2f31bf1265c7b39165ccb61562,0xc12bf0590393904d1562c198465c562c,0x65c204d652965c212e01865c1562c765,0xcc65c2200b65c0662c662c03a65c0001,0x64296b1d56eb361666934c060d65c662,0xa34cb979d175c65b1d61075c898e65c5,0x6d18575c2eb3265c1faf088275c6915c,0xd898875c76d76d4b9429775c296b1d57,0xd1c8d88bed76d88a75c04029294bd576,0xa5b1bf16176db98085c6a15c65b34c76,0xc576d558485c76d76d576d618285c11d,0xcb9985c676d5885c1785cb94b96df685,0x775c4bd65b1d03212125c2e088a85,0xf85c5c1cb1db1de85c005bf05c1c5c1c,0xc7095c00b65c0465c272655c2225c7e0,0x5c788195c2087e3de3d005bf0ab8be65,0xc4b155c0b15c0cae3d06bd09fd008849,0x5c0e3de3dab8bf65c8995c6bd55c8795,0xc1c00ea02bf272855c2be088888888b9,0x5c07c1c877c1c7c1c00cb0bb8b075c77,0x91651210100834f7c1c7884a5c21e0b9,0x315917b3923911121211212390395915,0x91112121212158d9a5c219c95c258d12,0xbb3bf158d58d124f1269f58d2cdd3925,0x84b4a5c201192ab195c1e58d1abd234b,0x4fa5c4b1d6593d1208ded2ced158d58d,0xb1deb30bfb1d2bf15ce34cbab1d6b029,0xb295c93d93d4ba429b1d29c75cb1d93d,0x1d93db1d3b5cba880b5c93d3b5a5c89a,0xcba79f93dba9cd29ba485b5cb1d4b5cb,0xc2e93d09ba33b7be55c93d93d2b2bc15,0x7b5c93d93d0b1b7bfba0b1d89baab395,0xc82d54f6656bb5cb1d66100689b5cba8,0x5bb6bf55603f3a985c6bed61111e6044,0x8bf65fd568abf616688cb5c57b5c134f,0x15fd1255c5144c5fdf9d1f175d9bf82d,0x95c5fd5fdf7ff93af85c55fd115ad65c,0x1e01c5cf95fd56b2bced1fbd80655bb6,0xc20525c6e031d00caca1e0406b059039,0x78c1c8c1cabbb175c78c1c865c272a55,0xe01e291e393bcb5c8c1c76b2bded21e8,0x5c2e6b0060ca02c5c762c003e29be392,0x984c5c762c89296b0039390089762c3c,0x86c5c8e45c725c189444c862c0e290e3,0x989862c1a0deed1e298eed4e29ee3908,0x862c89292939398bc5cca89862c862c8,0x3980d5c89544c862c0e290e3988dc5c1,0x62c8929293939874f89862c64f2e296e,0xaf189644c962c09da33c5c0e2984d5c8,0x9da309da38eed1e29a0d51e29486d5cf,0xa3292988d5c4962c962c891594da3090,0x9239cd5c2239390bd5c4ad5c1962c89d,0xa22020ea22ed5c1891922dd5c42cb095,0x5c22e0d7222825c2944c3fd221a9922e,0xe5c202fd5c3fd9b228d5c9b229b25bbc,0xd0eea23e5c23fd3fd22e5c9b21e5c220,0xeaea2eaea21aea995bcc5c0eea2e0de0,0xa99ea2ea23923fd3fd9d5c1a991a1a99,0x98b109591cb61639391188cbf3fd3fd1,0x555a5a255c1a44c3a5a4c5c5a192df42,0xdf1ad5c13a13a19b119b11dc5c15a661,0x5c118e5c5a615a9b1ebf2df3a15acbf2,0xdf3a3ad915a5a5c5c0e9b12df13ad99e,0x13a3ad915a5a3a11d1d51e5a2dfb44c2,0x297b3932df2df3ad99b15a5a4bfd5c39,0x4ca62c44359593ae5c363ca333394293,0x3191be5c434359359359333355c119d4,0x44be5c4eb3ee5c1a62c19343598ce5c3,0xb62c44439409eb3eb34411aae44cb62c,0x62caa44138fe5c4411443943944461e4,0x65933455c6619f44c50666435934411b,0xb1e644643cb639429659596593297bcb,0x973f194459596659b663435981f5c662,0xfcaab19ab19192e44e590593f5c59111,0x1cf0304297b39595911191944595980c,0x9ce5ceb994b997f5c1191954d54d5959,0xc9b2855c4954d454c54d89f09a0de5c9,0x9eb994b992cf54d882b1b1f5c754dfe5,0x4b994b991aea99df5c490e54d94f9a09,0xf5c9a2f5c99e0d9a54d99fbfeb99eb99,0xd54d006c99ff5c99a4f8b3954d54d495,0x959359331e39291e39290e39106c4954,0x1b1919595930e5935911e311196ed195,0x391e29390e8b1119195959334b8f5c39,0x444341e30bf8b89e9dc62c4434332e29,0x6ca9c62c8944334b9f5c392989a9443,0x95930e59ca0e7b39595929595900e592,0x9ab19192e42e59459591119754c19445,0xe5c16ad91e169e119194459594baf5c3,0x1117e1c16ad9113a117e1c99f7e1c11e,0x3e00e397e1c7e1c11206cd9114b2cf39,0x6c6530060ca0306cd62c1e06b07e3906,0x3939706c6d62c5606c30039390056840,0x644434de39b55c65b54ce62c04344434,0x6e62c51e439398806c5629464ca43444,0xd46435e39c55c65a9fe62c433939a06c,0xf30e395cf6e62c54cf439398b06c56a0,0xb6659336661934e3915916619d54c547,0x931406c615966519116c3393986cfab9,0x633da33a0d8966446292962216ce54c7,0x13b4f6667965336316c8566537b393cb,0x661da361613a0d51e679416c66583f51,0x816c2239390716c79665513668516c55,0xbd222020ea22916c6519287937b39392,0xf22e0d7221b806c222492b9f4fd22991,0x16c22ea2c16c202b16c4fda16c224b6c,0xd0eea21b906cea99ea2e16c24fd4fd2d,0x1b316c994fd99016c0eea299ea2e0de0,0x338cf494fd4fd7cf99ea2ea23924fd49,0x4f1c364c4f1c3dd33606c8e329329343,0x6c3934f1ca9116c1e3e2d7b1e3e55ca9,0xe659666591e6c4fa94f1c4f1c1e33ba1,0x51e62ba06c1e65464c592fd9111706c5,0xd55c4fd911663bb16ccb6551119b1d1d,0xf19764c0959aadcb61919eb37b3939aa,0x98326cab1959099cf1091ab190e59193,0x3d03d4526ccb09597b3981d59119095,0xd864c03d857f09595981d3986d61ca19,0xc091909591ab1959098f55c119a64c03,0x103d19d26c09c26c59888826c1918626,0xff26c09626c265c1b64c8bd09bade26c,0xb09cb09635097b39acfcb63d2d0909b2,0x4f5947b39291b19d2d09d2dd2d14094c,0xd2da2f09eb309d8d3236c091d2d0909d,0x6c39309d2d3eb3eb379bcf0909d2d7ed,0x3929390979d2d2e09293d2d09eb30943,0x47d1736c6b0909d2dd2deb3eb38ccf09,0xd2d18836c109726c11bf1165c9fd2d09,0xed15d2d109d2d1d2d11609a36c161609,0x9acdda8d36c10916d2d51098b36c409e,0x46cda09d2dda8f36c099cfd2dd9fd2d0,0x6c098346c0964f246cd2dd2d09d2d091,0x3da46c35959946c3988ecf09d2dd2d54,0xeabcd5959d46c0c46c0b46c61919b3db,0x26c2bf49b3d274cb3d174c77f4a9a57d,0x3d0cf1a6b4bccf6cf2b3d09a05b426ca,0xeb3d356c4a256c9aea81fdb3d8fcf7b,0x16ceaea9ab3dea9aea656c9a08456c49,0xb3d495f5c9a1a4a6b4b3bd4f4ab3d4a0,0xc49b3db3d0df4a756cea39b3de0d9a0e,0x37b1e397b39397b1e397b39a56c9a956,0xc109eb3eb35959c26c591119374c19eb,0x37bfcf393959ab19ab19195959359546,0x93409eb309eb3eb333095959111919eb,0x9d26c09765ca9df1c474cdf1c09e8d32,0x909df1c09df1ca9116c3309df1c3090,0x610909b56ca9df1cdf1ceb37bf46c393,0x4cf62c4ed51d167d1391161161166391,0x11f62c1113a1551d1f62c2e1e26c1557,0xe5900e5911f62c5b56c51d117b1fdcb6,0xc19090959f8d7b395959ca0e59459291,0x1919ecf12e095910eab190e591119674,0xe00e6b00111919090959597b156c39ab,0x72c00c56c5ecb096eb300390296b061,0x72c89002929e56c3008960060ca0d56c,0xb1619874c19059359292959359f56c60,0x9ca5935912e29390e2959659593590e8,0x1619195959292959598066c9b6395965,0xb310e294266c6689974c5c56c0ecbeb3,0x9298b138466c456650e294366c30966e,0x6d429866c1a766c296b0eb3666c46658,0xf1a990cb01a991a4a99966c6898966d6,0xb466cdb71a066c2075c4966db3f66da3,0x66d1a99c66ccb0994a99b66c66d1a1a4,0x1a994a994a0e99166c99ea99d66c490e,0x99e66c99291a66d49566c0e1a99e0d1a,0x56c6e339359333f66c4966d66d1a991a,0xc2931111e31933311b02ce74cb02c33e,0x661166466643e611b02cb02c1e32ba66,0x66c2965556662e16665e9f53ad9f56c6,0x68970d444292946feb3553ad966112bb,0xf46d5c444375c484c70d284c44446f29,0x488276c470d266c4470d4176c4076cbc,0xd4015c429d0d59776c39676c4576c70d,0x97f4d0d80fc5d29f03c65bdca0e70d34,0x5cd0d0b275c5bd70d584c70d384c70d4,0x6c0e70d4d0d470df26c216c70d70d47d,0x85f3186c38f76c70d70de76c48888887,0x292936a0d7b33444292934076c684c43,0x286c412d34434442bacf334b3444da43,0xcaa784c12d44fdf4486c34386c12d433,0x48586c312d4b344da444176c4575c925,0x4986c38786c4412d4aa12d366c1e412d,0x12df9f12d4733c33939448a86c12daa4,0x9398c86c0e12d43412d36e39675ca25c,0x44196c2929b9eb38f86c12d12de86c43,0xf09d44496c0396c0296c6a0d8900d00d,0xdc84c00db84cc2f2ab9e1f1a833ca0,0xcffe5c8d5c02a06b376ca76ca75cb25c,0x8596c700d466c1a00d00d0cf3b786c2c,0x8d96c0e00dc96c2ab96c1a888796c00d,0xd4f316c00d00dfbf2a9d5c1a0a6c2a08,0xa1a7b2a00d1a5f5c2a3b886cea286c3b,0xd3a6c1a81a6c2900de0d2a1e00d566c1,0x63309443292933096a6c2a84a6c00d00,0xa332c76cd84c793eb339439590959309,0x2d3379359097b3933909eb33eb3133d,0x9eb309eb309da3133092b102d31a6c19,0xbf102de84c02d5ed79a33c339387a6c5,0x790e02d113302d7902d3abd797b476c3,0xa6c79aa6c102d02d9a6c3bb596c29319,0xc172ceb343e2940e2940e2940e29429b,0xc43409eb3eb344e76c4c75cc25c89f84,0xa6c3bb696c292944172c489172c44e86,0x66544629296636ea6c448ca6c172c899,0x6c1161103ff76cbed6094cd2f56f2929,0x96168fa6c5ca6c14a6c5551e65513ba8,0xac33c3a119d293a3a656629291b6c3a0,0x8d11ad5c3af7f6a9b576c50af48dd9d6,0x65548d48d5548d3a113bb86c5a386c14,0x4442b6c6a48d5da6c3aaa6c1cb796c29,0x4466f4b0f792944ca3e43b6c59443940,0x6c79aa7944bd5c4f75cd25caa294cc3d,0x9cb896c294aac3d44666c1e4c3d43b23,0xe70d15b6cda0b1bfa6cc3daa44ba6c7,0x94c70d594c70da5f77d6df6b6c6e25c5,0x36c416c70d70d47b6c48085ce25c70d6,0x70d70d88888cb6c40e70d48888b6c5b8,0xc4b9f25caa794ca12cb9794c6c482c6c,0xa12c445c6c4da1e45b936c79aa7947b6,0x8c6c797c6cb9446c6c4a12c44a12c4aa,0x2dc0f1da3bc6cdada31e489c6ca12caa,0xda63a0d50eda3488b6c285c112d894c1,0x12d14145ba36cda1da312d1da38eedda,0xdafc6c4ec6c112d12dda3da38cc6c40e,0x12dda48ab6c385ccaf12d994c12d0d6c,0x2d12d5d6cda83d6c41e12d81d6cda12d,0xd6c44411aaa94c272c0918d6c486d6c1,0x98ad6c44272c4441141409091091449,0xa0d50e00db91cd6cdab91e411272caa1,0xdc3f00db5fb9887d48fd6cb98dd6c6b9,0x7c6cb98eb6c785cb98135c00db91af00,0xe6c1e00d5b5bcc6c6bb36c516c00d00d,0xd8889e6c0e00d888883e6c00d00d81,0xe6ca0d2e00d5b5bdc6c6bc36c616c00d,0xc6090953109da3109888fe6c00d00d8d,0x90c6c1102dd3f02d109da343109133f6,0xc7902d11109da3546c1090913109da37,0x115f6c1da1da14f6c2b1102d02dab1e6,0xe02d15b1c6c885c102d0a4c02dda6f6c,0x666af6c6887f6c102d02dab2e6ca0d10,0xb2c6c985c66651a4c51129291e656661,0xf6c5511ab3e6c55566616d6c11666115,0x2a4c48d197d291ad1b6c65ef6c61688b,0xab4e6ca0d6548d17bec6c148d5b3c6c5,0x444207c11e4107c4448ff6c48d57f6c1,0xc6c44bf335caa3a4cc3d6dd792929445,0xaac3d448d6c4fc6c48bd36c79aa79444,0x7c42bbf6cc3daa8f6c79ab5e6c44c3d4,0x4a4cc3d7ddccd298607cc3d48407c430,0x3dc3d8be36c716cc3dc3dc85c435cc3d,0x7c1e02bcf6cc3dc3d3b0bab6e6ca0d4c,0x7afa3d004a73d21e02907c019190080,0xa3da07c22cd6cd46c2721cf2946c2049,0x959010eb4c190097b3959005959b07c,0x191911e095959659caab190e59294e59,0x1daa2e0807c01119190909390e59a3d0,0x45c07c4cf1d01acb1e0cb039dc07c0f,0xcf1d88e07c496cd07c7f1d196c1cf220,0x4dd5c40a35c05aff1d42940044079117,0xf1d4464ca4f1d3e4a46c79aa79594394,0x391e08317cf1daa29444217c79f1d0aa,0x61e18e0caca1e0617c4006b0517c5900,0x66558717c111e03e6556]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_2 : List (List Nat) := decSt W_tab 527 [0x8536d48c1e1bd4f,0x40b614ab0c327,0xe4e65048572d87,0x6f3137034121,0xe4e65048572d88,0x6f311cd74795,0xe4e65048572d85,0x943b7976a5a2,0x6f3137077e4d,0x6f3137f903db,0x6f3137077e68,0x6f327123df01,0x6f3137077e64,0x40b614ab0c32c,0x6f3137077e02,0x36038142c8,0x6f3137077e03,0x3603748c26,0x6f3137077e00,0x4801b01d13,0x6f3137077472,0x6f31370773f5,0x6f311cd74fd1,0x943b7976adde,0x6f3137034a18,0x6f3137034a37,0x6f313703499b,0x6f313703495e,0x3603705781,0x6f313703495b,0x4801abe86e,0x6f31370773e9,0x6f3137077412,0xe4e650485737d0,0x943b7976afed,0x6f311cd75211,0x6f311cd75238,0x6f311cd7523a,0x3164c9f8e5c,0x6f311cd751dd,0x47e77ff0f0,0xe4e650485731b9,0x6f31370773cb,0x6f3137085c4d,0x6f3137d2dfed,0xe4e650485731b5,0x6f311cd74bc2,0x36037481ea,0x6f35082890f0,0x943b7976a9d6,0x943b7b557aa8,0x943b7976aa4d,0x943d1c3a7108,0x943b7976a9d2,0x47e77fead5,0x9c16fca1d635]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_2 : LevelNA s15_T 8 s15_d_8_2 := levelStepA_fast (nl := 1386) (nx := s15_x_7) (decHints s15_P 2481 [0xd00143c015f00031d31d00c07c0907c0,0xcd46c8917c2b2de35c1e0e35c08c4c31,0x3c0a7d8d17c31d8b17c731d496c1add6,0xed5cf35c6935c004b935c00c4c31d0e3,0x7c39027c39f17cb46c916c31d31d7f5c,0x327c29227ced6c296c966c31d31d5912,0xd88827c31d31d888427c31d0ca2e31d4,0x2c27c2f0d2cb002b27c2239239005982,0x5f22ea22427c11919287935959239392,0xe6cfcf2f0d28f5c224929c4cf0d2299c,0xd2037cea2f27c2392592e27cf0dd27c1,0x17c1233d190ef0d22be07c322137c2f0,0xdaff0d2e3ff0d1c4cf0d08f21b76f8bb,0x2f0df0d2e6c596ca66cf0df0d4a5c24b,0x17c4b294b6b0048437cf0df0d8237c0,0x7c29291aeb31a737c7c0d9b20099637c,0xba1a991a4a99db717c8989c0dc0d44f0,0xf5c1a5a5c245cc0d8afc0d2c4ce93c1a,0x7c291a4ba837cc0d237c696c1ac0d1a9,0xc3bad37c1ac37c1ac0d1ab37c1a1a893,0x2bbfd9b2b817cbae2d890ec0dba09a07,0xbfba5b9edc0dbacc4cc0d8edc0d8ddba,0xd4bd27c01ac0dc0df46ca16cc0dc0d7,0x47ce17c047c6535c600cb5c8e37cc0dc,0xd317c3a18b740d8447c1a8247c200491,0x4cf93c02f49d7d89bd17c66f95540d40,0xb16c834ff9445c49d35c40ddc4c40d4c,0x940d8b437c40d40d83e6c796cb66c1fd,0x40d40d88888947cf98747c6647c1c5cf,0x9dd1d50e40df91b117c3a1b1b07c6bf9,0xec4c40d6af40d0a3cf92bf1f3bdf93b2,0xd40d5b1b5be27c02e40d2cffd5c40df9,0x4e0ea00057c000e0de0d1e0f47c00040,0x87051c7e6c996c99799eaea27ea2992,0x457c0ea008257c051c7157c99ea2390,0x9b2256c9a2a3d29a1e5c2557c0a3da3d,0xa3da3d656c9a657c2e0da3da3d294f9a,0xc4ab27c2757c2590a3da3d8e6ca96c4a,0xe0de0d1e0a57c000957c49a3da3d857,0xc1a9971a994a2729922e0cb1e0b57c00,0x8d57c372c71a99c57c26b0087372cb96,0x67c2a2e5c1af57c0f1df1d0cb00457c0,0xc2a1af1d1a356cd16cf1df1d94f2aea0,0x7c40f1df1d0a6c2a8167ce0d0ef1dc96,0x67c1e08667cf1df1d637c2a567c1a836,0x272492c67c6e0e0de0d1e08a67c1e088,0xd67c21e87472c499e6cd96c497472c49,0x31d31d0f57c0557c0077c49472c788,0xea177c456ce16c31d31ddf5c3e5cc67c,0x577cae6ce96cd66c31d31d656c88277c,0xd31d888777c31d06b2e31d0a6c677c1a,0xd2f0deaea21a99ea202147c88b77c31,0xc2f0df0d2367c2757c2ea2ea2e77ceae,0xd99756ceaea2f0deaea2a4f99ea2777,0x9f0df0df77c8b392f0d49de6c1a6c99f,0xd6bc57cea387ceaf0dea287cea8087c4,0xdf0dee6c2a6ce66cf0df0d9bd67c0ef0,0x901a8687cf0df0d8487c39f0de0deaf0,0x91a99887c1ae0d99c0d1a1a99ea991a9,0x5c991a999be67c0ec0d567c1a1a994a9,0xc0d3a6c1a1a99c0d1a1a994a994a99ff,0xac87c1a88987cc0dc0d487c99291ac0d,0xbf67c0ec0d5b157ce87c1ad87c1ac0d1,0x77c29c0de0d1ac0dc0d0df7cfc0dc0d9,0x297c49ea49635c49088f87cc0dc0d4bf,0xc49257ce0d4940d40d697c49597c1a88,0xf494940d49cbf89b077c490e40d7bd57,0x498fe6c84a6cf66c4940d40d956c498c,0x888888797c40d40d4b1b687cdb61e40d,0xe40d106cdbf0e40d7b3b4b357c40d40d,0x397b3940d40d4b1b5b087cd1d40de0d2,0xd4c19eb37b0e3910e59ca0e59459297b,0x9b27c259ab19191eb3eb37b4e3911190,0x45959297b397b3900e59111919eb3393,0xecb66191d4c19eb37b398bca0e59e97c,0x939e77cc27c5959663f6c60966eb37b5,0xe3eb333eb333eb9e329343661919eb33,0xd1beb333eb3339a5ca992d2d4c92deb2,0xbe16111f97ca992d92df77cd27c39392,0x32d3d4c32d1a3cd9119b151119b1119b,0xf97cd9087ce27c39132dd9119b1119b1,0xe397b1e3910eab190e59090e5932d32d,0x93959ab19191eb3eb311195d4c19eb33,0xeab190e590a7c0e59111919eb3f27c23,0x11196d4c1933397b39397b2e397b3910,0x11191933287c037c393959ab191911e3,0x397b1e1b190e592a7c091e591a7c0e59,0x19195f6c109eb3eb311197d4c19eb33e,0x3393593111919eb3387c137c393959ab,0x5c92d8d4c92d18fce3133392d3333a7c,0xc237c29392d92d9a6c33392d33308d54,0x7c37a7c392d36a7c3384a7c92d92d487,0xd92d26d645c92d9d4c92d3eb3eb3098a,0x9159189a7c92d92d587c337c29339392,0xa3c96f7e119132d111ca7c31e1ba7c13,0xc1aa6c11132d32dced11132dad4c32d6,0x132d32d3b4a7c687c437c6132d1117f6,0x7a3ca6f9b19b19b1132d18ea7c1da7c1,0xb5a7c787c537cd1d13910e32dbd4c32d,0xb30b7c444ca4442942959439432d32d3,0xb3eb30e2944f745c89dd4c572c40ecbe,0x929293a7c3637c017c4489572c41ecbe,0xa444a0d29429594394044481b7c572c8,0x2ecb0966eb329296689ed4c529cbeb3c,0x9644fa6c66589298b13887c737c44664,0xa3a1b7c89bb44a929293aeb383b7c292,0xa0b5c845cfd4c28f0e3ad9663a521d15,0xc21d21d8ca6c3a3a8d921d3a51dd9a93,0xad951dd985b7c6d92b6c3a21d4a7c987,0x3a1d9bbd93ad92b7c3a21d21d7b7c3a3,0xd921d0e4c21dbbd3a3ad951dd95d921d,0x7c837c293a21d3a3ad951dd9206cd93a,0x98b7c444894440944421d21d5a7cd9a8,0xeb32b5ca45c892e4c572ceb33e2941e2,0xc572c896a7c38937c29294489572ceb3,0x31e2942e294cb09444094440944489b7,0x294489672c1e33b5cb45c893e4c672c3,0x44db7c4448bb7c672c7b33c87cb37c39,0x34b5c8b894e4c772ceb36e2989444094,0x897a7c3d87cc37c292944891b09eb3eb,0x95b5cc45c895e4c872ceb3eb7ca9772c,0x3e87cd37c0e2989872c29cbeb3eb3292,0x9c3d4cf6c1c7c29298fb7c872c898a7c,0xc89a921d21d09a93a94c7ca982c7c9ba,0xd8fb7c3a3aeb7ca93a21da9bb7c3a9b7,0xfa9a921d87b5ceafa921d6e4c21da9dc,0x9a7ca9f87ce37c63a0e21da9b56ca9c4,0xb7c21d21d8886c7c3a007c5c7c21d21d,0x1e21d7e4c21d9ddecd3a21d3acb7c3aa,0x7c3a1e121d21d9bdb097cf37cd1d3a29,0x666be4c6568bc7c6616665fd68bf55ac,0xc52c7c1047c827c56df6c60b6c6168bf,0xa582d82d41d7c298fc7c59ec7c139dc7,0x2b54f665ce4c82d48fb6f1fcd02b54fc,0x1da27c56af6cea6c6582d16182d16e5c,0x939ae082d682d5eb6bba7c1147ce17c3,0x3e655661e1600ca02d7c51e0296b1e03,0x1909090593d7c1e596655eb4b7c111e0,0x59caab190e5929296e5909596619de4c,0x90e59297c247c66ef6c6096609093959,0xbc7c48d63a1e5114d7c3a66191909093,0x3a666551611abf6ee4cfa3c3a651e636,0xb6c6555115d7c3a53a1397c3a561b6c6,0xf6665fe4c5116656663666cc7c648d61,0x295511497c347cfb7c3a5666166611bb,0x9896096eb3bb5c6890f4c1adeb3a0d6e,0x7c444111ad61ad89ca7c3597c447c292,0xca454e416611594394446651f4c5046d,0x15a7d7c66552944411697c547c662944,0x1dd7c665582d82d8bd7c3a89d7c18d7c,0x1ebf54f4c82d33f843c1ead6568ed7c6,0x6bda7c18747c82d6927c0e7c582d182d,0x655f4c5f9943c11653e6dd7c6682d5fb,0x6551e1663e7c51e62e7c3a1e61e7c16,0x119b1119b1119b155fb6b7c1166947c8,0xb11156f4c972ccbdd919b16161116661,0x6972c58c7cd911997ca47ccb6115d919,0xe5c157f4c568f51d664e7c61113e611e,0x1a97cb47c596556656665e7c3a661119,0x3ad911bbd96e7c3a3ad9559c7c51d661,0x43f3a3ad91d9653a66616ed7cd1d53a5,0x7c2963ad9553ad91d9113ad958f4c1ad,0xd53a13a7e7c3a1ad53ad9ea7c1b97cc4,0xc7c3a11ad59f4c1ad159d65616fd7c1a,0x3a11663a4e61ad5fa7c1c97cd47c2960,0xc46665655116616115af4c5668e7c66a,0x55667b7c3a11d97ce47]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := (s15_d_8_0 ++ (s15_d_8_1 ++ s15_d_8_2))
theorem s15_l_8 : LevelNA s15_T 8 s15_d_8 := (LevelNA_append s15_l_8_0 (LevelNA_append s15_l_8_1 s15_l_8_2))
def s15_x_8 := toC16 s15_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_8 : 259 = s15_d_8.length := by decide +kernel
def s15_d_9 : List (List Nat) := decSt W_tab 527 [0x6f31370773bf,0x6f31378f11dd,0x6f31370773c6,0x6f31d41c05ae,0x360c2dd506,0x6f31370773c1,0x274b4dc705fc2,0x6f313707b37f,0x6f3279dd322b,0x6f313707c1e8,0x22ac40e361f24,0x6f3137ec4d33,0x14cf1a3875d4a,0xa1bbd11cf9,0x6f31370773b3,0x3603813a88,0x6f31370773b7,0x360381387d,0x6f31370773b8,0x36037481db,0x6f31370773b5,0x4801b012c8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelNA s15_T 9 s15_d_9 := levelStepA_fast (nl := 259) (nx := s15_x_8) (decHints s15_P 944 [0xdb5d33964d39f3d0e8bca0e3924d0e39,0xd38d884d338d335d4e39815d38d74d38,0x4d3982ad38d38d96d33939804d393938,0xcd3959552c397b3901068d552c009396,0xca055d552cc6d19a4d0b6d29a6d09591,0xd0f6d39e6d019184ad09190978d0d6d1,0x9b0e293cd2939292cd1552c197fd0988,0x2985cd898fd952c2907dcbeb34cd0e29,0xcd3898d292989952c7ad1ecbeb3eb30e,0x17d56d2907d6b0b5d8b8d952c8929296,0x987cd56d56da4d0865d39b4d46b027d0,0xd089fdca0c8d56d8cd56d37d429456d2,0xbcd56d56dacd047d2988aad056d56d75,0x88888888888877d7b8fd9b74d8888888,0x5dca5062c6888efd2960dd1cb6888888,0x62c161062c188800f577d062c7b5cd11,0x5d40f6062c58810f1883dd65680bd650,0x882bde3de3d89b8800f087de3d06ad02,0xf2c2ee3d75d0298885dde3de3d78d039,0xf0e39c0f08b0fe3de3d888880f0ca082,0xcaca1e398bfad89cada72c0e290e394d,0xd89a72c6dd2e293e3929393985df1e8b,0x3c34297b3988dda72c8929291e3987d,0xb397b3929393960f11997db72ca4d594,0xf191add599dd3ca59b72c3d5f4294297,0xe3901f1b72c19f0f59e5f29bdd398d0,0x3c1e392bd65ccdc72c7cd31cd39394bd,0x9811f5688df6537df4e8bcaca1e398f0,0x2c9ad095935d39713c6c72c5613c31e3,0x9d72c397b3978d598813c55f119a7dd7,0x191add59cb0988831f0919097df39395,0xf1d72c1961f0951f398bdfca59d72c19,0xd689bfde72c292916f0ecbeb381f5971,0xf1e299b0ecb096eb3292991f2939295d,0xeb84dcdf6e72c891e29b1f38a1f89626,0x975d48ddfdb0bda0d29da0d37d47ad29,0x48e23c39d23c86b8dfa0da0dd5f46dd2,0x8869dca41ea0d26f2929a0d4a0d29add,0x39da0deb45d733c4846fa0da0dd1f298,0x88a33c87b313ca0da0d8833cdb1bda0d,0x896f390888143ca0da0d88866f1ea0d,0xbe6d0804d88943c0caca0ee0d08b6f6b,0xab80f0845fe0d0cfde0dd7de0daad08a,0xe0de0dbb7ba1fe0de0d8b11fe0de0d6b,0x5f8653c0ee0d888880ede0de0d88812f,0xee0dbb7b5bde0de0d8bf5fe0de0d6bc,0xe39290e3907f39806de0de0d8882edca,0x9dcd33dbad3f6d2e39f53c8bca3933d0,0xbd319351f0e3933d0e39bdd0e3985f11,0x63c398163c133d19063c3ab12f191bb6,0x10f33decd33dd8d6cd39463c3933d393,0xababeddca3933d33dbb8bb1f33d33dfb,0xb29e2d0e29390e2982f29817f33d33d8,0x20f89fcde2d47d0ecbeb32929a63c299,0xe2dd1f0e29e2d0ecbeb3eb3e5f0e29fb,0x2d29e63c298827fe2d89563c3abfdd89,0x2dfb30fe2deade2dfb96d57f2992f29e,0xe2d4b3babe6f9b29e2de2d9b613ce2de,0x87f677f2988b2f6391573c688867fe2d,0xb8fb40f6559dd1dbcdb8d12ad2b6d1d5,0x1d689b89bcdf65d1d71f1713c61d1d16,0xd8888884edd1d54b2b17f1ab0edd1d5d,0xd1d8b3bdd1ddfdd1d57dabeb3add1dd1,0xd1dd1d4b2b5b2babf5dca2e]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
def s15_x_9 := toC16 s15_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_9 : 22 = s15_d_9.length := by decide +kernel
def s15_d_10 : List (List Nat) := decSt W_tab 527 [0x3603813a83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_10 : LevelNA s15_T 10 s15_d_10 := levelStepA_fast (nl := 22) (nx := s15_x_9) (decHints s15_P 32 [0xdcaca845dcaca88815dca74dca88824d,0x8c6dcaca888883adcaca8886]) s15_cfg s15_l_9 s15_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 11 := lowSearchA s15_B s15_l_10 (by decide +kernel)

def s16_T : Nat := 14965373252937414519
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,32,36),(3,16,24),(4,8,24),(5,3,35)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (18374966859414961920,11,[5,1,0,2,4]) := mkSliceA (w := 8) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceDA := [(18374966859414961920,11,[5,1,0,2,4])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[1,2,10,12,18,34,35,45,51,53,57,62,63],[3,19,26,38,44,60,61])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,1024,4096,262144,17179869184,34359738368,35184372088832,2251799813685248,9007199254740992,144115188075855872,4611686018427387904,9223372036854775808]
def s16_QM : List Nat := [8,524288,67108864,274877906944,17592186044416,1152921504606846976,2305843009213693952]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 127 13 7 128 (ofL [72624976668147841,16909320]) (ofL [1152921504606846975,2147483647]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_11 : List (List Nat) := decSt W_tab 527 [0x4bf699e1599cd5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_11 : LevelNA s16_T 11 s16_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1cfe0]) s16_cfg (LevelNA_nil s16_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 12 := lowSearchA s16_B s16_l_11 (by decide +kernel)

def T_raw : Nat := 14965373252937414519
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s16_B (by change LowNA s16_R s16_T 12; exact s16_L) h hlt

end PEqualNP.Outside.L_lib_24799

theorem PEqualNP.Outside.L_lib_24799 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14965373252937414519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_24799.lower 11 h
  omega

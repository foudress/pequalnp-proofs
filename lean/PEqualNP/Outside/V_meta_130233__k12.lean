import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130233__k12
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
def W_tab : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xff00ff00ff00ff00,0x5555555555555555,0xffff0000ffff,0xf000f000f000f000,0x3333333333333333,0xffffaaaaffffaaaa,0xff00ff00ff00ff,0xcccc0000cccc0000,0xf0f0f0f0f0f0f0f,0xaaaa0000aaaa0000,0xfff0fff0fff0fff,0x5050505050505050],[0xf0f00000f0f0,0xff00aa00ff00aa00,0xaa00aa00aa00aa00,0xf0f00000f0f00000,0xfcccfcccfcccfccc,0xaaaaffffaaaaffff,0xa0a0a0a0a0a0a0a0,0x555500005555,0x5555000055550000,0x8888888888888888,0xff000000ff000000,0xcc00cc00cc00cc00,0xaaaa0000aaaa,0xfaaafaaafaaafaaa,0xeeeeaaaaeeeeaaaa,0x4444444444444444],[0xcccc0000cccc,0xffff5555ffff5555,0xfffff000fffff000,0xcccc8888cccc8888,0x3333ffff3333ffff,0xeeeeeeeeeeeeeeee,0xccc0ccc0ccc0ccc,0xc0c0c0c0c0c0c0c0,0x5500550055005500,0xfafaaaaafafaaaaa,0xcccc4444cccc4444,0xf333f333f333f333,0xf0f0a0a0f0f0a0a0,0xee00aa00ee00aa00,0xf000fffff000ffff,0xa000a000a000a000],[0xffaaaaaaffaaaaaa,0xccccfcfcccccfcfc,0x5555ffff5555ffff,0xaaaafafaaaaafafa,0xf0000000f0000000,0xffffccccffffcccc,0xa0a0f0f0a0a0f0f0,0xa000aaaaa000aaaa,0xff000000ff00,0xf000a000f000a000,0xffffaa00ffffaa00,0xffff3333ffff3333,0x555055505550555,0xffff8888ffff8888,0xf555f555f555f555,0x8888000088880000],[0xff55ff00ff55ff,0xf0fffff0f0fffff,0xbbbbbbbbbbbbbbbb,0xfa00aa00fa00aa00,0xffffa0a0ffffa0a0,0x3333bbbb3333bbbb,0xfaaaf000faaaf000,0xffff4444ffff4444,0xaaaaeeeeaaaaeeee,0xc0c00000c0c00000,0xfff00000fff0000,0xfaaa0000faaa0000,0xc000c000c000c000,0x5f5f5f5f5f5f5f5f,0xee00ee00ee00ee00,0xa0a00000a0a00000],[0xff00a000ff00a000,0x1111555511115555,0x55ff55ff55ff55ff,0xaaa0aaa0aaa0aaa,0xf0f05050f0f05050,0x7777777777777777,0xcc000000cc000000,0x5050000050500000,0xaa00ffffaa00ffff,0x8888ffff8888ffff,0xccccffffccccffff,0xf000f050f000f050,0x5050f0f05050f0f0,0xfcccf000fcccf000,0xffff5050ffff5050,0x4444000044440000],[0xfffffaaafffffaaa,0xffffa000ffffa000,0x8888cccc8888cccc,0xc0c0c0c0c0c0c0c,0xfafafafafafafafa,0xffaaffaaffaaffaa,0xaaaa5555aaaa5555,0xa000ffffa000ffff,0x505000005050,0xafffaaaaafffaaaa,0xeeee0000eeee0000,0x5000500050005000,0xc888c888c888c888,0xaaaaa000aaaaa000,0xccccc000ccccc000,0xaaaaffaaaaaaffaa],[0xf888f888f888f888,0xfff0aaa0fff0aaa,0xfff00000fff,0xffffeeeeffffeeee,0x4040404040404040,0xf000f555f000f555,0xbbbb0000bbbb0000,0xfaaaaaaafaaaaaaa,0xa0a0ffffa0a0ffff,0xaa000000aa000000,0xffffff00ffffff,0x5555444455554444,0xeeccaa00eeccaa00,0xbbbb3333bbbb3333,0xeaaaeaaaeaaaeaaa,0x3333777733337777],[0xeaeaaaaaeaeaaaaa,0xf0a0a0a0f0a0a0a0,0xfcf0fcf0fcf0fcf0,0xa000f0f0a000f0f0,0x3333f3f33333f3f3,0xaeeeaeeeaeeeaeee,0xc0c08080c0c08080,0xe0e0a0a0e0e0a0a0,0xffff5500ffff5500,0xcccceeeecccceeee,0xfff0fff0fff0fff0,0x7070707070707070,0xff00ff55ff00ff55,0x5555aaaa5555aaaa,0xf0f0b0b0f0f0b0b0,0x3030f0f03030f0f0],[0xf3333333f3333333,0xcccc8080cccc8080,0xececa0a0ececa0a0,0x55555500555555,0x505555505055555,0xcc888888cc888888,0xffffbbbbffffbbbb,0xc8c88888c8c88888,0x5500000055000000,0xaa00ff00aa00ff00,0xfa00fa00fa00fa00,0xfcccf444fcccf444,0xcccc5555cccc5555,0xf444f444f444f444,0xaaaafaaaaaaafaaa,0xf000f0f0f000f0f0],[0x8080808080808080,0x8800880088008800,0xff888888ff888888,0x7777000077770000,0xeeaaaaaaeeaaaaaa,0xcccc8800cccc8800,0xf0f5f5f0f0f5f5f,0xaaaa2222aaaa2222,0xf0000000f000,0xaaffaaffaaffaaff,0xafff0555afff0555,0xf888f000f888f000,0xfccc5444fccc5444,0x5fff00005fff,0xb333b333b333b333,0x3333aaaa3333aaaa],[0x5000555550005555,0xf030f030f030f030,0xf000faaaf000faaa,0xf000fcccf000fccc,0x777700007777,0xeeee0000eeee,0x5f5f00005f5f,0xf0f0a000f0f0a000,0x55ff000055ff,0xfaf0aa00faf0aa00,0x4400440044004400,0xbbbbffffbbbbffff,0xdddd5555dddd5555,0x5555111155551111,0xafaaafaaafaaafaa,0xf000f000f000f00],[0xf0fff0fff0fff0ff,0x33ff33ff33ff33ff,0xcccfcfc0cccfcfc,0xfcccfcfcfcccfcfc,0x8080f0f08080f0f0,0x8888f8f88888f8f8,0xaa00faf0aa00faf0,0xff00bb00ff00bb00,0x2222aaaa2222aaaa,0xf0f08080f0f08080,0xf8f88888f8f88888,0xffa0a0a0ffa0a0a0,0x50f050f050f050f0,0x4444cccc4444cccc,0xffffc000ffffc000,0xea00aa00ea00aa00],[0xc0c00000c0c0,0xddddccccddddcccc,0x5555500055555000,0xf555f000f555f000,0xffff0cccffff0ccc,0xafafffffafafffff,0xdddd0000dddd0000,0xff005500ff005500,0xaaaa8888aaaa8888,0xffa0ffa0ffa0ffa0,0xf0a0f0a0f0a0f0a0,0xa0a0a0a0a0a0a0a,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xa000f555a000f555,0xfff05550fff0555],[0x5fff55555fff5555,0x8f8f0f0f8f8f0f0f,0x5550fff05550fff,0xf050f000f050f0,0xc000ffffc000ffff,0xc000ccccc000cccc,0x1111ffff1111ffff,0xec00a000ec00a000,0x4c4c4c4c4c4c4c4c,0x5f5f00005f5f0000,0x55ff000055ff0000,0xff00ee00ff00ee00,0xfcccecccfccceccc,0x444400004444,0x3f3fffff3f3fffff,0xe000a000e000a000],[0xc0ccccc0c0ccccc,0xf0f0f000f0f0f0,0xbbbb0000bbbb,0x4444ffff4444ffff,0x2222ffff2222ffff,0xdddd0000dddd,0x7777333377773333,0xeeeecccceeeecccc,0xdddddddddddddddd,0xfcfcfcfcfcfcfcfc,0xa0ffa0ffa0ffa0ff,0x8c8c8c8c8c8c8c8c,0xa0aaa0aaa0aaa0aa,0x505050505050505,0xfaf0faf0faf0faf0,0xafafafafafafafaf],[0xaaaa5050aaaa5050,0xfcccfcdcfcccfcdc,0xeccceeeeeccceeee,0x5000faaa5000faaa,0xaaaaf0f0aaaaf0f0,0xfff0faf0fff0faf,0x88ff00ff88ff00ff,0x1010505010105050,0x3333cccc3333cccc,0xaeeeaaaaaeeeaaaa,0x7333733373337333,0xffffa222ffffa222,0x3333f3333333f333,0x5555055555550555,0xc444c444c444c444,0x5f5f0f0f5f5f0f0f],[0x5555050555550505,0x777077707770777,0xf8888888f8888888,0x888088808880888,0x888800008888,0x8888ff888888ff88,0x2222eeee2222eeee,0xcccc8000cccc8000,0xeccca000eccca000,0xa0a00000a0a0,0xa0a0ececa0a0ecec,0xa0a0ffa0a0a0ffa0,0x44cc44cc44cc44cc,0xaa000000aa00,0xaa00eeccaa00eecc,0xeaaac000eaaac000],[0xaaaaccccaaaacccc,0xfcccf888fcccf888,0xfff5fff0fff5fff,0xffcceeccffcceecc,0x1555155515551555,0xc0c04040c0c04040,0xaaaaeaeaaaaaeaea,0xcc000000cc00,0x11ff55ff11ff55ff,0xfeeefaaafeeefaaa,0x3330fff03330fff,0xccc00000ccc0000,0x555555505555555,0xeeeeeaaaeeeeeaaa,0xaaaaafffaaaaafff,0xffff5000ffff5000],[0xa222a222a222a222,0xf3330000f3330000,0xfaaafffffaaaffff,0xf5550000f5550000,0x5ff55ff05ff55ff,0xf5f55555f5f55555,0xcccccc00cccccc,0x4444555544445555,0xa0a0e0e0a0a0e0e0,0xa0a0f0a0a0a0f0a0,0xcc008800cc008800,0x3300ff003300ff00,0x8888aaaa8888aaaa,0xf8f8f8f8f8f8f8f8,0xc8c8c8c8c8c8c8c8,0x33003300330033],[0xffccffccffccffcc,0x5ff05ff05ff05ff,0xaa0aaa0aaa0aaa0a,0xcc0ccc0ccc0ccc0c,0xff0fff0fff0fff0f,0xeca0eca0eca0eca0,0xfcf8fcf8fcf8fcf8,0xf0a0f0a0f0a0f0a,0xe0a0e0a0e0a0e0a0,0x30f030f030f030f,0xc000c000c000c00,0xeeaaeeaaeeaaeeaa,0xfff55550fff5555,0xafffafafafffafaf,0xccc0c8c0ccc0c8c,0xecccfcfcecccfcfc],[0xa000fafaa000fafa,0x7770fff07770fff,0x3333b3b33333b3b3,0x3333bb333333bb33,0xafaf5555afaf5555,0x3333eeee3333eeee,0x3333444433334444,0x3333666633336666,0xf030b030f030b030,0x9999555599995555,0xf111f555f111f555,0xeee0aaa0eee0aaa,0xf010f050f010f050,0xa555a555a555a555,0x5555f5555555f555,0x8888dddd8888dddd],[0xf8880000f8880000,0xf0808080f0808080,0xff5fff00ff5fff,0x5f5f0a0a5f5f0a0a,0xeca0a0a0eca0a0a0,0x13135f5f13135f5f,0x8080cccc8080cccc,0x55ff00aa55ff00aa,0xeac0aa00eac0aa00,0xe0c0a000e0c0a000,0x113355ff113355ff,0x8800cccc8800cccc,0x5555cccc5555cccc,0xaaa00000aaa0000,0xff33bb33ff33bb33,0xccccaaaaccccaaaa],[0x1515555515155555,0x4040000040400000,0xffff4040ffff4040,0x8080c0c08080c0c0,0xe0a0a0a0e0a0a0a0,0x1155555511555555,0xffff4400ffff4400,0xaaaaeeaaaaaaeeaa,0xeecceecceecceecc,0x1f1f5f5f1f1f5f5f,0xff11ff55ff11ff55,0x555ffff0555ffff,0x555000005550000,0xeaaa0000eaaa0000,0xffff0aaaffff0aaa,0xf4f44444f4f44444],[0xaeaeeeeeaeaeeeee,0xf5f5f5f0f5f5f5f,0xff444444ff444444,0xaaeeeeeeaaeeeeee,0xf0f04040f0f04040,0xcccc4040cccc4040,0x5050ffff5050ffff,0xcccc4400cccc4400,0xf0f05000f0f05000,0x550000005500,0x5500ffff5500ffff,0xcc004400cc004400,0x5500ff005500ff00,0x3333111133331111,0x8888c8c88888c8c8,0x8888cc888888cc88],[0x5555005555550055,0xffff8080ffff8080,0xffff8800ffff8800,0xff008800ff008800,0xccccddddccccdddd,0xff555555ff555555,0xffffffff00000000]]

def s0_T : Nat := 13672292666396491197
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[1]],[0,2,3,4,5,7],[1,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,4,8,16,32,128]
def s0_QM : List Nat := [2,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[2,3,4,0,7,5,10,1,8,9,14,15,6]]
def s0_d_3 : List (List Nat) := decSt W_tab 408 [0x327beb3,0x486ab,0x27b4243,0x28d73,0x51e1d,0x7ad25]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 6 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 408 [0x4116f62,0x46cdeb3,0x411aa43,0x3f40e8973,0x4116f4e,0x28d76,0x4116f55,0x51955]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 6) (nx := s0_x_3) (decHints s0_P 10 [0x8812680043]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 8 = s0_d_4.length := by decide +kernel
def s0_d_5 : List (List Nat) := decSt W_tab 408 [0x28d73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_5 : LevelNA s0_T 5 s0_d_5 := levelStepA_fast (nl := 8) (nx := s0_x_4) (decHints s0_P 12 [0x84987b888085b83]) s0_cfg s0_l_4 s0_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 6 := lowSearchA s0_B s0_l_5 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := decSt W_tab 408 [0x28d73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 10055284024492657547
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,8,128]
def s2_QM : List Nat := [4,16,32,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 408 [0x28d73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9852337469565601978
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SlicePropA s3_R s3_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceDA := [(17361641481138401520,4,[0,1,3])]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16,32,128,2048,32768]
def s3_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_3 : List (List Nat) := decSt W_tab 408 [0x4117088]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 408 [0x5137a6373,0x14403b76,0x14403d11,0x4116f53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 1) (nx := s3_x_3) (decHints s3_P 1 [1]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 4 = s3_d_4.length := by decide +kernel
def s3_d_5 : List (List Nat) := decSt W_tab 408 [0x14403b73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelNA s3_T 5 s3_d_5 := levelStepA_fast (nl := 4) (nx := s3_x_4) (decHints s3_P 8 [0x40820800]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 6 := lowSearchA s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := decSt W_tab 408 [0x28d73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 4 := lowSearchA s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12462776235714718964
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SlicePropA s5_R s5_T (14757395258967641292,6,[0,2,3]) := mkSliceA (w := 2) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SlicePropA s5_R s5_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SlicePropA s5_R s5_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceDA := [(14757395258967641292,6,[0,2,3]),(6148914691236517205,4,[1,2,3]),(18374966859414961920,4,[0,1,2])]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(1,[]),(2,[]),(0,[(2,1,0)]),(0,[(2,2,0)]),(0,[(1,0,1),(0,3,2)]),(0,[(0,0,2),(1,3,1)]),(0,[]),(0,[(1,0,2),(0,1,3)]),(0,[(0,1,2),(1,1,2)]),(0,[(2,0,0)]),(0,[(2,0,0),(2,1,0)]),(0,[(2,0,0),(2,2,0)]),(0,[(2,1,0),(2,2,0)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)])]
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[2,4,5,6,7,10,11,13,15],[0,1,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,16,32,64,128,1024,2048,8192,32768]
def s5_QM : List Nat := [1,2,8,256,512,4096,16384]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 20 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[1,2,7,3,10,4,29,5,22,23,18,20,21,24,25,27],[28,30,31,34,17,26,32,35,36,38,15,19,0,11,12,13],[33,37,14,16,39,41,42,44,45,46,47,50,51,54,55,56],[57,62,68,69,6,8,9,40,43,48,49,52,53,58,59,60],[61,63,64,65,66,67,70,71,72,73]]
def s5_d_4 : List (List Nat) := decSt W_tab 408 [0x372865555,0x4117043,0x2737a9f76,0x2737d2b55,0x411708a,0x20465ebf85,0x14403d2f,0x14404234,0x144d009c,0x827fe43,0x14403e04,0x414942b,0x14403c2f,0x1446de6d,0xc46a6ab,0x1443f2f5,0x1444c555,0x1774abd5,0x412fdc3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 19 = s5_d_4.length := by decide +kernel
def s5_d_5 : List (List Nat) := decSt W_tab 408 [0x37283c973,0x21db2dcb87,0x292299c9b87,0x204a6dbf75,0x67bc97f73,0x21db2dcb83,0x28e152def73,0x22b5c7ef73,0x2737a9f73,0x21db2dcb76,0x21db305755,0x20465ec046,0x28ba5c4bf53,0x244a998773,0x69410d95b,0x204a6db915,0x67bc97913,0x204885edf3,0x292299c9b76,0x292299f2755,0x20bbc1f173,0x380d0ec5b33,0x20466dfb36,0x20465ebf57,0x2062b51955,0x69410d953,0x380e10beb76,0x380e10e7755,0x20465ebf58,0x20465ebf71,0x204a6da45d,0x67bc9645b,0x20465ec420,0x20465ec439,0x20465ec41d,0x1442cc1d,0x20465ec41b,0x411741b,0x2046605283,0x20466159dc,0x14403d6c,0x20465ec008,0x67bc96f83,0x204a6db054,0x204cf040d5,0x144561dc,0x204a6db038,0x830e9e41755,0x204a6daf83,0x8205f83,0x20465fc973,0x234f9cb373,0x67d718f53,0x4dd36867f53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelNA s5_T 5 s5_d_5 := levelStepA_fast (nl := 19) (nx := s5_x_4) (decHints s5_P 73 [0x82772b118098197fb858fb81394a84a,0x68b806a66b30fb5a7904283eb8e0d697,0xa613b98884b89338a7aa98a937922338,0x1a807]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 54 = s5_d_5.length := by decide +kernel
def s5_d_6 : List (List Nat) := decSt W_tab 408 [0x20465ebf5f,0x21db2dcb73,0x20465ebf5b,0x292299c9b73,0x20466dfb33,0x380e10beb73,0x20465ebf4e,0x14403b76,0x20465ebf55,0x1442c755,0x20465ebf53,0x4116f53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelNA s5_T 6 s5_d_6 := levelStepA_fast (nl := 54) (nx := s5_x_5) (decHints s5_P 200 [0x2a2a2b49087bbb00aa84900398002200,0x9db00b9cb806908a02088db2a6188d92,0x229b9f0d011cac91a19a120edb80098f,0xd1da23afb8018801d29ea1da299b29b,0x4830d441a06040021d011d241120d3a1,0x3851d088850d44202bea2e4041d031d0,0x3b1d38890d35b1bfa1e35b19181d271d,0x121e1d08a0d333b30d23332bf9338c1d,0x5512d15102d1a0d570d100d15510af1d,0x5b90d554b40d215556b59]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 12 = s5_d_6.length := by decide +kernel
def s5_d_7 : List (List Nat) := decSt W_tab 408 [0x14403b73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelNA s5_T 7 s5_d_7 := levelStepA_fast (nl := 12) (nx := s5_x_6) (decHints s5_P 18 [0x8888922888fb2e2888bb22]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 8 := lowSearchA s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 3399988123389603631
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [1,2,4,8,32]
def s6_QM : List Nat := [16,64,128]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := decSt W_tab 408 [0x28d73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 4 := lowSearchA s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 12463057714986462453
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (1085102592571150095,4,[1,3,0]) := mkSliceA (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SlicePropA s7_R s7_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SlicePropA s7_R s7_T (14757395258967641292,6,[0,2,3]) := mkSliceA (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SlicePropA s7_R s7_T (3689348814741910323,4,[2,0,3]) := mkSliceA (w := 0) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceDA := [(1085102592571150095,4,[1,3,0]),(18374966859414961920,4,[0,1,2]),(6148914691236517205,4,[1,2,3]),(14757395258967641292,6,[0,2,3]),(3689348814741910323,4,[2,0,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,0,1),(1,3,2)]),(3,[(2,2,0)]),(3,[(0,0,2),(1,3,1)]),(3,[]),(4,[]),(3,[(1,0,2),(0,1,3)]),(3,[(2,0,0)]),(3,[(1,1,2)]),(3,[(2,0,0),(2,1,0)]),(3,[(2,0,0),(2,2,0)]),(3,[(2,1,0),(2,2,0)]),(3,[(2,1,0)]),(3,[(0,0,1)]),(3,[(1,0,1)]),(3,[(0,0,2)]),(3,[(1,0,2)]),(3,[(0,1,2)])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[0,2,4,5,6,7,10,11,13,15],[1,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1,4,16,32,64,128,1024,2048,8192,32768]
def s7_QM : List Nat := [2,8,256,512,4096,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 20 63 10 6 64 18300341342965825 1152921504606846975 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,6,2,7,4,9,14,25,27,20,23,24,30,43,45],[52,21,22,26,28,29,31,32,34,35,38,39,42,44,46,47],[48,49,51,55,33,36,40,41,10,50,12,53,54,13,56,57],[58,18,37,11,16,17,61,62,63,64,67,71,72,3,5,8],[15,19,59,60,65,66,68,69,70,73,74,75,76]]
def s7_d_4 : List (List Nat) := decSt W_tab 408 [0x19cecfaf7,0x14423fd3,0x4117043,0x158b0dbb,0x19e37045b,0x19cecfae6,0x19cecd3ca,0x19d3167d5,0x177c475b,0x1441987e,0x166f0c15,0x1669f5f6,0x1442c890,0x178186e3,0x158a7983,0x158a6e5e,0x158a7195,0x14403e52,0x212529113,0x45379f1,0x4537eb9,0x14404292,0x1484d69d,0x4537e9b,0x144681fd,0x144562c3,0x71611b83,0x45483f3,0x14419a16,0x16719655,0x14404234,0x144d009c,0x827fe43,0x414942b,0x14403c2f,0x1445ecfc,0xc46a6ab,0x1443f2f5,0x412fdc3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 39 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 408 [0x37283c973,0x292299c9b87,0x2046a0c9df,0x67bc97f73,0x21db2dcb83,0x21db2df4e3,0x22b5c7ef73,0x21db2dcb76,0x21db305755,0x20465ec046,0x28ba5c4bf53,0x244a998773,0x2046a0c9db,0x204a6db915,0x67bc97913,0x19cecfae3,0x1441987b,0x1669f5f3,0x292299c9b76,0x292299f2755,0x2049a51da3,0x2254a008e3,0x158a6e5b,0x20466e24a3,0x2046a0c9ce,0x144064e6,0x14403dca,0x2046a0c9d5,0x1484d1d5,0x45379d3,0x20bbc1f173,0x20466dfb36,0x69410d953,0x14419a13,0x380e10beb76,0x380e10e7755,0x20465ebf71,0x204a6da45d,0x67bc9645b,0x20465ec420,0x20465ec439,0x20465ec41d,0x1442cc1d,0x20465ec41b,0x411741b,0x14403d6c,0x20465ec008,0x67bc96f83,0x204a6db054,0x144561dc,0x204a6db038,0x204a6daf83,0x8205f83,0x20465fc973,0x234f9cb373,0x67d718f53,0x4dd36867f53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 39) (nx := s7_x_4) (decHints s7_P 150 [0x90880902bdb61d3950b2908298183181,0x1b1b1980b2b098171de91810594d92c,0xb924488fa21adb093b0a28881a28b839,0x16a56922a2080b0b4a2197bda451bfa2,0xb134aaab0d8bea63a88a09a48a27b056,0x4830d110d21824899b0320d20d696899,0x8160d50d6a77983baa478b79ba50d30d,0x580d237a50d89]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 57 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 408 [0x20465ebf5f,0x21db2dcb73,0x20465ebf5b,0x292299c9b73,0x144064e3,0x20466dfb33,0x380e10beb73,0x20465ebf4e,0x14403b76,0x20465ebf55,0x1442c755,0x20465ebf53,0x4116f53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 57) (nx := s7_x_5) (decHints s7_P 242 [0xc0d4913391bb331a9119913290332233,0xdb33dbeb0349e932388abc0d19080924,0x90d2a0a0d8102da041a090dfb03998eb,0xa0886a485a088fa41a05b1ba9ea4003a,0x407b080891191daa816912124110d39,0x2a319363360d312400ba00d40d81230d,0x66231baa6791e63b1d3a1d36870d65a6,0x4bba17a7171c911d1d2c1d4113888e0d,0x3b70d2178a74bca77102d1f1d71821d7,0x1d08909a05500a22d1220412d3831d77,0x4b80d205555b395542d055032d031d50,0x3b21d55]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 13 = s7_d_6.length := by decide +kernel
def s7_d_7 : List (List Nat) := decSt W_tab 408 [0x14403b73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelNA s7_T 7 s7_d_7 := levelStepA_fast (nl := 13) (nx := s7_x_6) (decHints s7_P 20 [0x888d922888092491e2888cb22]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 8 := lowSearchA s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 13681300003092282845
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (17361641481138401520,6,[0,1,3]) := mkSliceA (w := 4) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceDA := [(17361641481138401520,6,[0,1,3])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[],[0,2,3,4,6,7,8,10,11,12,13,15],[1,5,9,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [1,4,8,16,64,128,256,1024,2048,4096,8192,32768]
def s8_QM : List Nat := [2,32,512,16384]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 1 15 12 4 16 18764998447377 281474976710655 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_6 : List (List Nat) := decSt W_tab 408 [0x14403b73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x5fe0]) s8_cfg (LevelNA_nil s8_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 7 := lowSearchA s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 3093457196460944110
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceDA := [(14757395258967641292,4,[0,2,3]),(17361641481138401520,4,[0,1,3])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s9_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 2 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,3,4,1,5]]
def s9_d_4 : List (List Nat) := decSt W_tab 408 [0x1442c75f,0x14520333,0x14403b76,0x4116f53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 4 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 408 [0x14403b73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 4) (nx := s9_x_4) (decHints s9_P 8 [0x58082001]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 6 := lowSearchA s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 12451517064844979404
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceDA := [(17361641481138401520,4,[0,1,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s10_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := decSt W_tab 408 [0x14403b73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 5 := lowSearchA s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 9870352142957185274
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceDA := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s11_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := decSt W_tab 408 [0x4116f53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelNA s11_T 3 s11_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := by decide +kernel
def s11_d_4 : List (List Nat) := decSt W_tab 408 [0x14403b73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 1 [0]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 5 := lowSearchA s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 9262356915991249034
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceDA := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,8,128,32768]
def s12_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 0 4095 4 12 4096 68736258049 281474976710655 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_4 : List (List Nat) := decSt W_tab 408 [0x14403b73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 5 := lowSearchA s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 12451595714286122068
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (13889313184910721216,6,[0,3,4]) := mkSliceA (w := 6) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SlicePropA s13_R s13_T (17361376567555522560,4,[0,1,3]) := mkSliceA (w := 20) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SlicePropA s13_R s13_T (71777214294589695,6,[1,4,2,0]) := mkSliceA (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SlicePropA s13_R s13_T (14699973487531969536,6,[0,2,4]) := mkSliceA (w := 10) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SlicePropA s13_R s13_T (6124988953138320640,4,[1,2,4]) := mkSliceA (w := 8) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SlicePropA s13_R s13_T (18374966859414961920,8,[0,1,2,4]) := mkSliceA (w := 8) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SlicePropA s13_R s13_T (5787213827046133840,4,[1,3,4]) := mkSliceA (w := 4) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SlicePropA s13_R s13_T (17361641481138401520,8,[0,1,3,4]) := mkSliceA (w := 4) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SlicePropA s13_R s13_T (14757395258967641292,7,[0,4,2,3]) := mkSliceA (w := 2) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SlicePropA s13_R s13_T (3472328296227680304,4,[3,0,4]) := mkSliceA (w := 4) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SlicePropA s13_R s13_T (67555025218437360,4,[1,4,0]) := mkSliceA (w := 4) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SlicePropA s13_R s13_T (6148914691236517205,6,[1,2,3,4]) := mkSliceA (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SlicePropA s13_R s13_T (18446462603027742720,5,[0,1,2,3]) := mkSliceA (w := 16) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SlicePropA s13_R s13_T (18374686483949813760,4,[0,1,2]) := mkSliceA (w := 24) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SlicePropA s13_R s13_T (281470681808895,5,[2,3,1,0]) := mkSliceA (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SlicePropA s13_R s13_T (3689348814741910323,5,[2,3,0,4]) := mkSliceA (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceDA := [(13889313184910721216,6,[0,3,4]),(17361376567555522560,4,[0,1,3]),(71777214294589695,6,[1,4,2,0]),(14699973487531969536,6,[0,2,4]),(6124988953138320640,4,[1,2,4]),(18374966859414961920,8,[0,1,2,4]),(5787213827046133840,4,[1,3,4]),(17361641481138401520,8,[0,1,3,4]),(14757395258967641292,7,[0,4,2,3]),(3472328296227680304,4,[3,0,4]),(67555025218437360,4,[1,4,0]),(6148914691236517205,6,[1,2,3,4]),(18446462603027742720,5,[0,1,2,3]),(18374686483949813760,4,[0,1,2]),(281470681808895,5,[2,3,1,0]),(3689348814741910323,5,[2,3,0,4])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_15
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,2,0)]),(2,[(1,3,1),(2,4,0)]),(3,[]),(4,[]),(0,[(2,0,0)]),(0,[(2,1,0)]),(5,[]),(6,[]),(7,[(2,3,0),(1,4,2),(0,0,5)]),(0,[(1,0,1),(0,3,2)]),(0,[(2,0,0),(2,2,0)]),(0,[(2,1,0),(2,2,0)]),(3,[(2,1,0)]),(7,[(2,0,0),(2,3,0)]),(7,[(2,0,0),(2,2,0)]),(3,[(2,0,0)]),(5,[(2,0,0),(2,2,0),(0,5,1)]),(5,[(2,0,0),(2,3,0)]),(0,[(2,0,0),(2,1,0)]),(5,[(2,3,0),(2,2,0),(0,5,1)]),(7,[(2,2,0),(2,3,0)]),(7,[(0,0,2),(2,3,0),(1,5,4)]),(8,[]),(7,[]),(0,[(0,0,2),(1,3,1)]),(9,[]),(2,[]),(10,[]),(3,[(2,2,0)]),(11,[]),(5,[(2,2,0),(2,3,0)]),(2,[(2,1,0)]),(8,[(2,0,0)]),(8,[(2,1,0)]),(12,[]),(2,[(2,3,0)]),(13,[]),(8,[(2,0,0),(2,1,0)]),(3,[(2,0,0),(2,2,0)]),(11,[(2,3,0)]),(2,[(2,0,0)]),(11,[(2,0,0)]),(0,[(0,0,1),(1,3,2)]),(14,[]),(3,[(0,0,1)]),(11,[(0,2,3)]),(7,[(1,0,3),(0,2,4),(2,0,0)]),(0,[(1,0,2),(0,1,3)]),(3,[(1,0,2)]),(2,[(1,3,1)]),(5,[(2,2,0)]),(5,[(2,2,0),(1,4,0)]),(0,[(0,0,1)]),(5,[(2,3,0)]),(5,[(0,2,3),(1,0,4),(2,5,0)]),(5,[(2,3,0),(1,4,0)]),(7,[(2,3,0),(1,4,0)]),(0,[(0,0,2)]),(7,[(1,0,3),(0,1,3),(0,0,2)]),(7,[(1,0,3),(0,1,3),(1,5,2)]),(7,[(1,0,3),(0,1,3),(2,0,0)]),(7,[(1,0,3),(0,1,3),(2,5,0)]),(7,[(1,0,3),(0,1,3),(2,2,0)]),(7,[(1,0,3),(0,1,4),(1,5,2)]),(7,[(1,0,3),(0,1,4),(2,0,0)]),(7,[(1,0,3),(0,1,4),(2,2,0)]),(7,[(2,2,0),(1,0,3),(0,4,5)]),(5,[(2,0,0),(2,2,0)]),(15,[]),(3,[(1,0,2),(0,1,3)]),(5,[(2,0,0)]),(7,[(0,1,3),(1,0,4),(0,5,2)]),(7,[(0,1,3),(0,0,2),(1,5,4)]),(7,[(0,1,3),(1,0,2),(1,4,2)]),(7,[(0,1,3),(1,4,2),(0,2,3)]),(7,[(0,1,3),(1,4,2),(2,0,0)]),(7,[(0,1,3),(1,4,2),(2,2,0)]),(7,[(0,1,3),(1,4,2),(2,5,0)]),(7,[(0,1,3),(1,4,2),(2,3,0)]),(7,[(0,1,3),(2,0,0),(0,5,3)]),(7,[(0,1,3),(2,0,0),(2,4,0)]),(7,[(0,1,3),(2,0,0),(2,2,0)]),(7,[(0,1,3),(2,0,0),(2,3,0)]),(7,[(0,1,3),(2,4,0),(2,2,0)]),(7,[(0,1,3),(2,2,0),(0,5,4)]),(7,[(0,1,3),(2,2,0),(2,3,0)]),(7,[(0,1,3),(2,3,0),(1,5,0)]),(5,[(1,0,2),(1,1,2),(0,4,3)]),(3,[(0,1,2)]),(7,[(1,0,2),(2,0,0)]),(7,[(2,0,0)]),(3,[(2,0,0),(2,1,0)]),(3,[(2,1,0),(2,2,0)]),(7,[(2,2,0),(0,4,1),(2,3,0)]),(7,[(2,2,0),(0,4,3),(1,5,0)]),(5,[(2,3,0),(1,4,2),(0,0,5)]),(5,[(0,0,2),(2,3,0)]),(7,[(1,0,2)]),(5,[(1,0,2),(2,4,0)]),(0,[(1,0,1)]),(5,[(1,0,2)]),(5,[(1,0,2),(2,3,0)]),(5,[(0,2,3)]),(5,[(0,2,3),(2,0,0)]),(0,[(0,1,2)]),(7,[(2,3,0),(1,4,2)]),(7,[(1,2,3),(0,1,4),(2,0,0)]),(7,[(1,2,3),(0,1,4),(2,2,0)]),(7,[(1,0,3),(2,0,0)]),(7,[(2,2,0)]),(7,[(2,3,0)]),(7,[(2,0,0),(2,2,0),(0,5,1)]),(7,[(2,0,0),(2,2,0),(2,3,0)]),(5,[(2,0,0),(2,2,0),(2,3,0)]),(7,[(2,2,0),(0,4,0),(0,4,1)]),(5,[(2,2,0),(0,4,1)]),(7,[(0,0,3),(2,3,0)]),(7,[(2,0,0),(0,4,3)]),(0,[(1,0,2)]),(7,[(0,0,1),(2,2,0)]),(7,[(0,0,1),(2,3,0)]),(5,[(0,0,1),(2,3,0)]),(8,[(0,0,1)]),(3,[(0,0,2)]),(8,[(1,0,1)]),(5,[(0,0,1),(1,4,2)]),(5,[(0,0,1),(2,2,0)]),(11,[(0,0,2)]),(7,[(0,0,2),(1,4,3)]),(7,[(0,0,2),(1,0,3)]),(5,[(0,0,2),(1,0,3)]),(7,[(0,0,2),(2,3,0)]),(7,[(0,0,3),(2,2,0)]),(7,[(1,0,3),(0,2,4)]),(5,[(0,0,2),(1,4,3),(2,1,0)]),(7,[(1,0,3),(2,2,0)]),(5,[(1,0,3),(0,2,4)]),(7,[(0,2,3),(1,0,4)]),(5,[(2,0,0),(0,4,2)]),(5,[(0,0,2),(2,3,0),(1,5,4)]),(5,[(0,0,3),(2,3,0)]),(5,[(1,0,3)]),(5,[(1,0,3),(2,0,0)]),(5,[(1,0,3),(2,2,0)]),(5,[(0,2,3),(1,0,4)]),(7,[(0,0,3),(0,1,3)]),(7,[(0,0,3),(1,0,2)]),(7,[(0,0,3),(1,4,2)]),(5,[(0,0,3),(1,4,2)]),(5,[(0,0,3),(1,0,2)]),(7,[(1,0,2),(0,4,3)]),(5,[(0,0,3),(2,2,0)]),(5,[(0,0,3),(0,2,3)]),(5,[(2,0,0),(0,4,3)]),(7,[(1,0,3),(0,1,3)]),(7,[(1,0,3),(0,1,4)]),(0,[(1,1,2)]),(5,[(0,1,2),(0,4,3)]),(7,[(0,1,3),(1,0,4)]),(7,[(0,1,3),(1,4,2)]),(5,[(0,1,3),(1,4,2)]),(7,[(0,1,3),(0,0,2)]),(7,[(0,1,3),(1,0,2)]),(7,[(0,1,3),(0,2,3)]),(7,[(0,1,3),(2,0,0)]),(7,[(0,1,3),(2,4,0)]),(7,[(0,1,3),(2,2,0)]),(7,[(0,1,3),(2,3,0)]),(5,[(1,0,2),(1,1,2)]),(5,[(1,0,2),(0,4,3)]),(5,[(1,0,2),(0,1,4)]),(5,[(1,0,2),(2,0,0)]),(5,[(1,0,2),(2,1,0)]),(7,[(1,0,2),(2,4,0)]),(7,[(1,0,2),(2,3,0)]),(5,[(1,1,2),(1,2,3)]),(7,[(0,2,3),(2,0,0)]),(7,[(0,2,3),(2,3,0)]),(7,[(1,2,3),(0,1,4)]),(5,[(1,2,3),(0,1,4)]),(7,[(1,2,3),(2,0,0)]),(5,[(1,2,3),(2,0,0)]),(5,[(1,2,3),(2,1,0)]),(7,[(2,0,0),(0,4,2)]),(7,[(2,2,0),(0,4,1)]),(7,[(2,2,0),(0,4,3)]),(5,[(2,3,0),(1,4,2)]),(7,[(1,0,2),(2,2,0)]),(7,[(1,2,3),(2,2,0)]),(7,[(2,2,0),(0,4,0)]),(5,[(0,2,3),(2,4,0)]),(5,[(0,2,3),(2,3,0)]),(7,[(1,0,3)]),(7,[(0,0,2)]),(7,[(0,0,3)]),(5,[(0,0,2),(1,4,3)]),(5,[(0,0,2)]),(7,[(0,2,3)]),(5,[(0,0,3)]),(7,[(0,1,3)]),(7,[(1,2,3)]),(5,[(1,2,3)])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[[]],[2,4,6,10,12,13,14,15,18,19,22,23,26,27,29,31],[0,3,5,7,8,9,11,17,20,21,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,16,64,1024,4096,8192,16384,32768,262144,524288,4194304,8388608,67108864,134217728,536870912,2147483648]
def s13_QM : List Nat := [1,8,32,128,256,512,2048,131072,1048576,2097152,16777216,33554432,268435456,1073741824]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 204 16383 16 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,1073807364]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[31,1,28,0,9,45,36,4,38,24,2,6,70,25,8,27],[5,34,35,29,41,17,30,37,120,112,33,92,50,7,15,55],[43,42,126,72,51,19,47,52,59,58,22,39,111,16,194,101],[12,158,119,32,69,124,99,110,196,54,125,14,49,104,13,40],[143,135,199,106,20,57,118,131,195,129,107,139,144,137,155,205],[219,46,122,133,48,140,186,134,149,202,211,212,214,10,148,200],[206,210,229,230,231,26,90,121,178,204,215,216,284,322,209,217],[218,240,316,348,370,389,390,91,96,132,185,187,221,222,225,233],[239,244,290,68,346,391,152,213,220,223,224,226,234,237,243,268],[270,302,321,323,349,394,400,95,436,530,145,175,207,208,3,241],[44,248,256,293,296,299,318,320,326,327,335,353,354,357,374,392],[94,427,98,435,440,441,105,508,528,538,544,549,552,553,565,138],[179,198,227,228,232,235,238,245,246,282,283,285,295,298,304,306],[314,315,317,319,324,328,329,330,337,341,344,345,347,356,362,373],[375,376,377,379,385,386,387,393,398,399,401,402,93,423,430,438],[451,452,492,494,495,113,505,114,509,529,547,550,551,563,570,575],[587,600,628,662,663,130,142,176,182,247,249,255,257,262,267,269],[271,272,275,277,279,281,287,288,291,297,305,307,309,311,325,336],[338,340,342,343,351,352,364,383,404,418,422,426,429,433,434,439],[446,447,450,460,462,465,473,475,484,490,491,504,506,507,515,525],[526,527,532,533,539,541,543,572,585,591,599,602,605,625,626,638],[641,661,666,669,673,676,1203,1218,236,23,250,252,258,260,263,266],[273,274,276,278,280,286,289,292,301,308,312,332,333,334,339,355],[359,360,361,363,365,372,380,384,388,396,406,411,414,416,417,419],[424,425,428,431,432,437,442,443,102,448,449,453,454,468,469,485],[486,487,493,510,512,513,518,519,520,521,523,524,531,535,537,542],[545,546,548,554,555,558,560,561,562,569,571,573,580,582,588,590],[598,607,613,622,623,629,632,633,635,637,640,644,646,648,656,664],[665,670,671,672,674,675,679,681,123,778,790,818,834,835,842,852],[972,1020,1022,1023,1026,1138,1139,1140,1142,1206,159,1208,1229,1230,1231,1526],[242,251,253,254,259,261,294,300,310,313,331,350,358,367,368,371],[381,395,407,413,420,421,444,445,455,456,458,459,461,466,467,470],[471,472,474,476,477,478,481,482]]
def s13_d_3 : List (List Nat) := decSt W_tab 408 [0x2068d519,0x174740295]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelNA s13_T 3 s13_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 2 = s13_d_3.length := by decide +kernel
def s13_d_4 : List (List Nat) := decSt W_tab 408 [0x2b84ee159,0x206896fd,0x2067ca49,0x1747401af,0x20465fcb0f,0x55b76a99,0x69411e50f,0x33a5851cc9,0x12c16893,0x111b0b0f,0x1b431a50e8,0x1b431cdcc0,0x25198e28260,0x103f03f0,0x20e1b5b0,0x20689718,0x23b82930,0x19ef0c579d,0x11e8d210,0x5517b951,0x11bda3d0,0x1045c3c6,0x109eaa4f,0x20d00247,0x20cff261,0xca78216f,0x206abe61,0x20f0fc69,0x1045af8b,0x206b858f,0x8a701f9,0x10390f6b,0xc4c528f,0x1045f9e8,0x12233df8,0x33a56a2fd1,0x20e209c7,0x20e209d1,0x2069ddd0,0x22f4e811,0x20692b29,0x319868347]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 3 [0x814d14d]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 42 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := decSt W_tab 408 [0x19d2b5b09a,0x455b9a82f4f,0x33a56930d1,0x19d6c5f2fb,0x204a6f02f7,0x19013378d40,0x1b982a8b40,0x19d6c569ef,0x33a569a9e7,0x19d6ff100f,0x33a5a35007,0x19ef0c0a0d,0x19ef0c0a0e,0x33a56a04bf,0x33a56a0657,0x204661b457,0x20466153c6,0x19e2e47c4f,0x2048162c8f,0x204661ea89,0x1b168e09d9,0x20a9c8f8417,0x20a9c92131f,0x204663610f,0x2046948157,0x1a1784dfd9,0x7425f49417,0x7425f7231f,0x40953bbcab,0x40891e5b03,0x19d3dc52c3,0x1a80c5b08e,0x11be522d30f,0x19ef0c09cc,0x19ef0c0a0f,0x694116275,0x33a5699d27,0x33a56a07ef,0x20466362a7,0x20473bc4b5,0x204b482115,0x20465f8cfd,0x40da52075b,0x69410d9af,0x33a568e179,0x7425f48faf,0x204661e8f1,0x204a6e3ef5,0x67bc9fef3,0x38db82f3faf,0x20465ec049,0x25198e22128,0x4094e04d8d,0x19d2c4ebbe,0x19d2b5c142,0x1a1784d9fe,0x19e2e55a99,0x19e2e7e4dd,0x19d2b68cdb,0x19e2e51c71,0x19e2e47c74,0x19e2e47c1b,0x3370271d2cbf,0x19e3174a65,0x1a245ba75e,0x1a23a9ddeb,0x889c4cb90f,0x1ca344b3959,0x1a482aa98d,0x19d2c4ec34,0x19d2c4ebdb,0xa7bfaf69cbf,0xc1ae37bae1,0x1a23bba525,0x879d48b521,0x19ef0f2301,0x19d6c51f07,0x33a5695eff,0x33a5691c19,0x33a584c521,0x33a9911fe9,0x19d2d463fc,0xcf39ac979,0x33a568e147,0x3467b90117,0x33a7f82416,0x33a5e545d6,0x3467b90121,0x204660d9fb,0x4098daebdc,0x4098dade5e,0x40a50277b0,0x33a57fac31,0x7425f48ff8,0x7425f584bb,0x4098db4cbd,0x20465fb4ce,0x25198f8ebe0,0x19e2e47e5f,0x19e2e47e60,0x19ef0c3df0,0x29419c278300,0x337027015260,0x40953bbcc8,0x4088bb4b98,0x40891e5b20,0x19d2c4ec0f,0x19d3dc52e0,0x4095015c10,0x1a23a9dd7a,0x1a23aa9453,0x1a23bba531,0xe1f8ace140,0x40955f4dc0,0x1ab974d558,0x1ab974da20,0x19d343f219,0x75e79aa17,0x75e7c391f,0x271e354bd40,0x4094e06389,0x4094d1260f,0x40a5027e07,0x19ef0c1e18,0x19d2b5b482,0x19d3dc52b6,0x19ef0c0e79,0x19d2b8438a,0x19d3dc5451,0x19ef0e9d81,0x2927e9d99d00,0xa7bfadac260,0x19d2b8ea97,0x19d2b653e2,0x67bca1077,0x19d6c4a311,0x1bad3d9633,0x1a18ed8a91,0x1d0d06d1976,0x1a179197e5,0x19d2bfe219,0x7425fec1df,0x19d6cc3e79,0x742a0b1e3f,0x19d2b5b4f4,0x67bd1611f,0x7425f5482b,0x74271dbe91,0x1a1aeea111,0x19dae03339,0x742e1f12ff,0x19d2b843fc,0x67fe555df,0xcf3988edf,0x19e44d2af6,0x19e44d3159,0x1cf84a03d9,0x1b43184628,0x228539071f,0x50a6028831f,0x1b431ad530,0x1b43188918,0x1de3fc9fe0,0x2b72eea9ac68,0x19d6c62c68,0x204661b468,0x19e2e47cca,0x19d2ff57f7,0x19d3257719,0x1a88e0d21d,0x72de5a217,0x72de8311f,0x128d0813f7f,0x19ef55b100,0x1f4b5f5f73,0x19ef0c0a50,0x19d2b5b0a4,0x1f537a979a,0x19e2e482d9,0x25e987ba959,0x19ef2584a0,0x19ef0c0ea0,0x33a57fb0a1,0x19d6c5704f,0x19d2b7527f,0xd17eddeb9,0x33a57fabff,0x33a57ff9e3,0x29419c24ddcd,0x19e317a9b8,0x19e3174710,0x2097534187,0x19e4995cdb,0x19e4995cde,0x19e4523dde,0x228d4c950f,0x1a95150b40,0x19e46e2e9b,0x19e47344c0,0x19e2e621ce,0x19e2f68498,0x19e46e2e9e,0x20f46eabd7,0x20466921af,0x19e2e47c21,0x20465fd49f,0x6c129aa329b,0x19e2e52139,0x204662f17f,0x2047ed921f,0x2046e7f25f,0x337027023fc7,0x20466068d7,0x2062b56dd1,0x2784ad8d199,0x69410debe,0x694136dc6,0x19d2b5b0a6,0x19d2c5feee,0x1a80c5dec6,0x694117a46,0x695c8468f,0x1a82872d78,0x11be5230147,0x694140489,0x694117a5d,0x33a5697091,0x694117a78,0x33a5697104,0x33a5db3335,0x3467b93747,0xe225e14a9b,0x1a23f38e50,0x19ef0cb248,0x1ea76988959,0x1a482abf89,0x1a481b820f,0x19ef0c1e3d,0xc1ae37be07,0x2927e9d6f7cd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelNA s13_T 5 s13_d_5_0 := levelStepA_fast (nl := 42) (nx := s13_x_4) (decHints s13_P 66 [0x7d8883d8872d2972d72d31183314d14d,0x67d778983b3780e1b364d893d8864d85,0xd74d338394396969880b33d833d2b67d,0x7b29bb72d53d82d882d53dbb72d74]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := decSt W_tab 408 [0x2954fb2f2c09,0x1a482aa967,0x1a482aa964,0xc1ae37fc2f,0xc1ae37f767,0xc1aeb1954f,0x19f0498900,0x33a7a6dc19,0xe2253494d9,0x264fc23ac03,0x1a23af064f,0x879d48b847,0x1a247f4203,0x1c8afcf503,0x1a24476090,0x264fc23ac06,0xdb6cdadc10,0x1a23b6a50f,0x879d505707,0x1a247f4206,0x1c8afcf506,0x8780f9fb6f,0x1a23bba9a1,0x879d5048b9,0x1a23af04b9,0x87892976f9,0x1a23bba4ff,0x1a23a9e538,0x1a23bbf2e3,0x879d48b9f5,0x879d48f66f,0x883b3670d9,0x8780ff5147,0x879dc519cf,0x1bb480e540,0x1c19a38d06,0x3a786e2bccf,0x347455534f,0x33a5697a21,0x33a67b2299,0xe1f084fe21,0xe1f0878d29,0xe1d83d92b9,0xe1f084f97f,0xe1f0854763,0x1ace1d2e9b,0x1acdaff92f,0x264fc029ed1,0x264fbf36157,0x1a80d75ed8,0x19daf1f467,0x33a996345f,0x19ef0ea867,0x19d6e5a83c,0x19daf1fe0f,0xcf39fddef,0x33a589db45,0x1c462b3f03,0x19d31dd397,0x1b26d124d1,0x1b26c1e757,0x19d2c011fc,0x19ef0c5c2e,0x19ef0c5766,0x33a57084b5,0x33a5ece957,0x33a5e54a97,0x3467b8f457,0x1c4e55a940,0x1d097d22d40,0x19d6e5c30f,0x33a58a0307,0x19d2c6918e,0x19ef0db478,0x1acdc1d589,0x1acdb2980f,0x1969702ce07,0x1ace1d2e9e,0x1acdaffdf7,0x264fc02a399,0x264fbf3661f,0x2650c24be17,0x19ef0c4918,0x1045ee98,0xdb6cb9e389,0xdb6caaa60f,0xdb7cdbfe07,0x1a80d763a0,0x19e716f667,0x33b5bb365f,0x19ef164727,0x19d6e5a825,0x19e717000f,0xcffc4dfef,0x33a5707511,0x33a589db40,0x1c462b3f06,0x19d2c4f1d6,0x19d31dd85f,0x694790257,0x1b26d12999,0x1b26c1ec1f,0x224878a1e17,0xdb7cdbee21,0x1a82873546,0x1a80c59bdf,0x11be52f7197,0x68c0a082f,0x19ef163be9,0x33b5a96b79,0x6941b3baf,0x68c196bef,0x19d2b71127,0x19d6cc4179,0xcffc248f9,0x19d2c4ebe1,0x19ef85fa17,0x19ef85fa21,0x8515dd217,0x33a5e2c061,0x33a570fdbf,0x33a57084b9,0x6941303ef,0x12f5c71be21,0x69411ee9f,0x3467c094b9,0x20e1ba17,0x6c1c71e1f03,0x1a82872d57,0x11eb1b6e2cf,0x1a80c5975c,0x11be522ccaf,0x1a80d75ed9,0x11c017919f9,0x19d2c590f9,0x19d3bde2e7,0x19dae03639,0x137f905af9,0x19ef0ee671,0x19d2c54149,0x19ef0f62c9,0x19ef8b09d1,0x69413ce57,0x33a9847975,0x33a9f9441f,0x694150b7f,0x6959fac1f,0x12f5c744d29,0x6949a0c5f,0x33aabf6079,0x346fd1a51f,0x19ef0eccf9,0x33a9d09cf9,0x694117d77,0x33a5694259,0x19d2b603cf,0x12f442a52b9,0x67c5011ef,0x3467b902af,0x19d2b68064,0x19d40531fc,0x68031a7a7,0x19d554548f,0x19daef99f9,0x13981754f9,0x19d2b6c4a7,0x67ccf126f,0xcf39db359,0x19d6c4e277,0x1a9914c2af,0x19d74105d7,0x1a9914c2b9,0xcf39d574b,0xcf39d56f5,0xcf402edaf,0xcf39d56f9,0xdb9db4eaf,0x142a35046f9,0xca7082af,0x19ef861393,0x1a8cfcabb3,0x19ef0c5dd1,0x1c566e5568,0x1ce88d8683,0x19ef864363,0x482ff9df959,0xa7bfadbafc7,0x33a5692285,0x33a5e545e5,0x33a5692289,0x12f5c71b97f,0x3467e9324f,0x33a56a7c47,0x48973470959,0x33a5e545e9,0x6941282d7,0x12f5ceba54f,0x33a5ef7539,0x12f5c720763,0x12f5ceba559,0x33a5692411,0x12f5c720dd1,0x20681dd1,0x33a7a96659,0x4086a121dc7,0x6969df807,0x694123b1f,0x4f14bc860cf,0x34683565cf,0x33a56a7ddf,0x1ae1edabd9,0x1b6bcf9b417,0x1b6bcfc431f,0x6c50d0593,0x20468c7cd6,0x2046c6e892,0x6c50d0a5b,0x19d2b8a45b,0x1a7cbe6583,0x2046695317,0x19e2e49206,0x19d31de84b,0x2046c6f847,0x19e2f19b1d,0x19d2c0431b,0x1a7cc60443,0x20f06f143f,0x721cad10f,0x2046c6e861,0x26da867ccf,0x204669b77f,0x25198e9b4c0,0x204f24343f,0x6807ff10f,0x6811ff6cf,0x20469196a1,0x2046918c8e,0x204661b461]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelNA s13_T 5 s13_d_5_1 := levelStepA_fast (nl := 42) (nx := s13_x_4) (decHints s13_P 109 [0x916d16d294b5a4b3955d55d18b23d45d,0x6d8865d426d480b6a5b46a88b78b7292,0xd6adaa3dc1d8a9d0b8826d5b80d8d983,0x8c9d29c3d8b3d29b3d3a3d9b13980d80,0xda3d15a6b61d0e20d8d9d61d510c46d8,0xd13f94d94d185d85d53de9d856d56d61,0xdf9d53d1bc3d95d416d0b77d8bf13f77,0xb80b65d118866]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (s13_d_5_0 ++ s13_d_5_1)
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := (LevelNA_append s13_l_5_0 s13_l_5_1)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 478 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := decSt W_tab 408 [0xa554a81a5cf,0x3376a04a333f,0x2944505fa573,0x2d770f7d6b33,0x1c86f09573,0x2927d18fc0cf,0xa7bfadab0c7,0xac966c770cb,0x33702ba8305f,0x19e2e7082a,0x292e49dfc6c3,0x33769f5146bf,0xa55498b438f,0x3370270140d1,0x27d9e8432cf33,0x27da4f7dbcda6,0x33702717bc7d,0x29419c24f3e6,0x33702754b1cf,0x27d9e8441eb36,0x27d9e8432af57,0x29419e20bfb6,0x292afb300553,0x27d9e94617b80,0x27d9e946181d9,0x27d9e94640c1d,0x27d9e8432b41b,0x27da4f7dbc417,0x29419c24c4c5,0x27da4f7de531f,0x29419c2753cd,0x27d9e88419f83,0x29419c8030a2,0x3370b8bd8237,0x2d3d0eab6b87,0xa559a21760f,0x2928b43fa562,0x29957bbd3e39,0x29957fc9943d,0x2927d18f8471,0xb91c7dc48437,0x29419c24c0a8,0x292883ab9d62,0x2928476254ca,0x29419c24e442,0x33709c6437f7,0x29436187d376,0x29419c24c05a,0x3642bce8ff4f,0x2945f1563f73,0x2d3cfe8bdb33,0x2941b87b19d4,0x2941b87b3e00,0x167ff469d4373,0x3206d605bb33,0x2bfa6786bb36,0x2bfa67777f57,0x2927e9d6da5a,0x489f44b2a594f,0x300f9882db33,0x19ef0c09d4,0x2927e9d6d9ec,0x2927d18fe3df,0xa7bfadad3d7,0x19ef0c2e00,0x2927d1c9d01f,0xa7bfb14c017,0x2927d18f73bc,0x2927d5d6348f,0xa55492ac46f,0x2927e9d6d9a2,0x2954fb2ef441,0xa7bfadada37,0x524f9f4537b9,0x2944cdde0f76,0x2e3f10e71f53,0x2ad812bfaf62,0x29419fa2d5b3,0x2d3d0eab6b76,0x2d3d0eadf755,0x337027010dc7,0x2927d19039eb,0x33702701b9e7,0x29419c284a29,0x2941a034a02d,0x2927d190602b,0x33702be011df,0x292e4a17a843,0x33769f89283f,0xa5549c3250f,0x2927d1c9e00b,0x3370273b6007,0x3370883097df,0x292ea6682e43,0x3376fbd9ae3f,0xa55a613ab0f,0x29419c2549f6,0x337027dde017,0x33712e22da37,0x29419c27d439,0x33702b1c7a7d,0x33702bea3adf,0x14a46f4002cf,0x2941a0342a3d,0x33769f93513f,0x2927d18fea3b,0xa5549cd4e0f,0x29419c24c00d,0x29419c24c00e,0x29419c24c05e,0x29419c256d1a,0x337027016a51,0x33702701788f,0x3370270214bf,0x337027b2d1b7,0x337027021657,0x3370270295d7,0x33702815e177,0x66f39d293eae,0x66ed29e842fe,0xc460ebdd117,0x29957c160ea3,0x66f39d293ee0,0x67477cbf0ea3,0x66f39d293ea6,0x66f39d29306d,0x3370b8d3d3e0,0x29957c1634e3,0x29419c8064e6,0x29419c8030c8,0x3370b910c9cf,0x66ed299470b3,0x66ed29e842f6,0x66db09ebb34f,0x29290942b360,0x29957cc541f3,0x67477d6e41f3,0x66f39dd871f6,0x66f39ccdc02f,0x3371d00d9b60,0x29957c0436f3,0x2928476254b3,0x29419c6e66f6,0x29419c24bf9a,0x33709c64134f,0x29957c15feb6,0x29286348ed89,0xb91d0f7ded4f,0x292863b8bea3,0x3370b8d3d3e1,0x29419c3e2ab0,0x3370b8d3d8a9,0x29419c803535,0x3370b8d3d897,0x29419c3e26df,0x29419c2780cf,0x3370b8d3f213,0x29290942b361,0xc460ebdc457,0x29290942b829,0x29290942b817,0x7b37cb817,0x29290942d193,0xc460ebdc605,0xc460eee024f,0x29297b0bdcb3,0x29419c24c470,0x3371d00da029,0x29419c24c4f7,0x3371d00da017,0x2e471ead07b76,0x33702708ac87,0x29419c24c4c6,0x33702708855e,0x29419c8030ab,0x29419c252edb,0x3370b8ba8bad,0x3370273122fe,0x3370b8bd908f,0x337027b2ad0f,0x3efd0fbd1cda3,0x3efca98577d11,0x3efd0fbd378c3,0x2785af85d11,0x20465ebff6,0x66f39ccdcdd0,0x66ed3953c4c9,0x66f39cce0707,0x29419c250718,0x29419ee96973,0x29419c6e6720,0x19e2e58f2b,0x33702b7f8c5f,0x20465ebfb0,0x66ed3953f7c9,0x66ed29252a0b,0x2927d65f5463,0x33702bd0d45f,0xa5549b3e78f,0x2a5ec10bd387,0x2b2bf2582971,0x2927d18f80cb,0x340e984b2ff6f,0x2b2bf2558da3,0x2c789a4270da3,0x2c59f4df64da6,0x2c59f4df63f6d,0x2c5858377bbd3,0x33702717bc7f,0x2b2bf2566333,0x29419c25a336,0x2927d2fa9953,0x3370286c194f,0x2c59a1e258376,0x2c59a1e258511,0x1b168e0376,0x1b168e0511,0x20a9c8f7f4f,0x2c598ea7c01d9,0x2c598da4d341b,0x2c59f4df64417,0x29419c24c4c7,0x2c598da4fc323,0x2c59f4df8d31f,0x29419c2753cf,0x2a5dc202a987,0x29957bbd3971,0x2927d18f7fa9,0xb91c7dc47f6f,0x67477c639db7,0x66f39ccdcdee,0x66f39ccddf4d,0x66d9d24f5bb3,0x33702717dbc0,0x29957bbac3f7,0x29419c24f42e,0x2927d1e351b3,0x33702754d1af,0x66ed6df3d9be,0x66ed6df3faf1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelNA s13_T 6 s13_d_6_0 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 208 [0x82814d4791e869fb1e4593d3d6959819,0x8b0d847db9847d79404e929b9172d83d,0x38698191a943bb9e964db941b83d120d,0x7943398690e59312969887943993deb4,0xf5d8f5d39433964d93d334823d59823d,0xb9412989b83d3824d20d82cb6a43d50d,0x2af984d6674d634d1924d193b0b33d19,0xa980d82b89980d000192a82b2a697b27,0x45d509106d8b01606d9a8ab00e88b000,0x3f16d8b02a555d855d92d790eb790219,0x9a41d26d29a9a65df9c2d26d28b2b8b1,0x736d78965d8926d091865d218936d]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := decSt W_tab 408 [0x66ed2924cf69,0x66ed39537cd4,0x66ed3953f499,0x66ed292526db,0x66f39cce36d7,0x29419c2536e8,0x66ed295a1023,0x66f39d03201f,0x29419c5a2030,0x66d9d26b394f,0x2927d1c23960,0x29419faa7473,0x29419dc2c487,0x292b74a2195f,0x292b74a227a3,0x292a1ed1bf33,0x29419d950bf6,0x29419c24c0ae,0x292a1c898b53,0x337271fb0b4f,0x292883ab9d5f,0x2928476254c7,0x29419c6e673e,0x29419c24df7a,0x292846f2b333,0x33709c64332f,0x2e4594befb76,0x2e4594befd11,0x2a5d8d624bbe,0x2a5d8d626cf1,0x29419c24dfbc,0x1f7f8a1185f2f,0x2927d190ce23,0x337027024e1f,0x29419c28b9b9,0x2927d190cfbb,0x2927d65a3fe3,0x33702bcbbfdf,0xa5549aed30f,0x2927d1c25acb,0x33702733dac7,0x2928269a15e3,0x33707c0b95df,0xa5599eea90f,0x29419c257b5e,0x3370282c9dd7,0xa5c0d9f57cf,0x29419c2805a1,0x33702b1c7a82,0x33702c38f89f,0x33707c133185,0x2927d1901ba3,0xa554a1c0bcf,0xa5599fb5605,0x29419c24c063,0x29419c24c064,0x337027019bb9,0x3370270316ef,0x337027029dcf,0x337027029f67,0x66ed39543ab9,0x66ed3956c4fd,0x2941a56e42e5,0x33702c3b82df,0x33769fe4993f,0x29957bba9da3,0x25eb2453967a3,0x337307c387a3,0x25f1fd71d1da3,0x25ecbf7874da6,0x25ecbf7873f6d,0x25ecbfbacfbd5,0x33702717bc81,0x29957bbb9313,0x29419c25c316,0x3370289ee64f,0x25ec583ed6b36,0x25ec583ed6cd1,0x29419df30736,0x29419df308d1,0x25ec5ed1c5f76,0x25ec5ed1c6111,0x25ec5c8ad5976,0x25ec5c8ad5b11,0x1a1784d976,0x1a1784db11,0x7425f48f4f,0x25ec5940d01d9,0x25ec5940f8c1d,0x25ecbf7874417,0x29419c24c4c9,0x25ec594121b25,0x25ecbf789d31f,0x29419c2753d1,0x66ed2d732955,0x66d9d277f94f,0x2927d1cef960,0x67818d552db3,0x66d9d24fc1bb,0x66d9ea7fe7b3,0x67477c639db3,0x66f39ccdcdf3,0x66f39ccdd8ed,0x66f3a0f39555,0x33702717d560,0x66ed29340651,0x66d9ea7ff2cf,0x2927e9d6f2e0,0x66ed9262fa91,0x66ed926584d5,0x66ed6df3f491,0x66ed6df67ed5,0x66ed39537c3d,0x66ed39537cd8,0x66ed3953fc91,0x66ed395686d5,0x66f39cce3ecf,0x29419c253ee0,0x66ed39813f25,0x66f39cf8f71f,0x29419c4ff730,0x66f3a105537f,0x2941a05c5390,0x29419fb49d73,0x29419d675383,0x2a3053943733,0x292eaea1d45d,0xa55ae4d5457,0x15455db6197f,0xa55ae4d5605,0x2929c37aad2b,0x292883ababa3,0x29419fb727b3,0x2929c3e9e8b3,0x2927eb0f4473,0x29cf8de48a73,0x29419d5d2a76,0x29419c24c0b3,0x2943921e6755,0x337218eba74f,0x292846f3193b,0x2928476254c3,0x2927ea208103,0x29cf8cf5c703,0x29419c6e6743,0x29419c24d91a,0x29421596ecd5,0x33709c642ccf,0x3819b81e9da3,0x3478a9059db3,0x2927d29c9e1b,0x2b0bb0082f5b,0x29e2e7a9f311,0x2927d18f7945,0x134807f16790f,0x2927ea020c59,0xa7bfb02f857,0x1a80c5971b,0xa7bff0f531f,0x2927e9d6d9a1,0x292887b7f35b,0x2954fb2ee919,0xa7bfadad89f,0xa7bfb02fa05,0xb77999bd90f,0x524f9f336ff9,0x2944890c5976,0x2944890c5b11,0x2a3054159883,0x2a3162cc0583,0x29d032a35983,0x2942421bf9c3,0x2942421c1491,0x29419c24d95d,0x3478a905a8cf,0x2927d304c25b,0x2929d7b7d55b,0x2a5d7d362311,0x2a5d81427915,0x2927d18f799c,0x1f7ded682f90f,0x29cf8cd75259,0x29cf90e3a85d,0x115a77eea8857,0x29cf94f00325,0x115a782f6e31f,0x115adf69ff97f,0x33702702a0ff,0x29419c288b81,0x33702702217f,0x29419c28bb51,0x2941a0351155,0x2941a50b3325,0x33702bd8731f,0x33769f81897f,0x2941e50cfde5,0x33706bda3ddf,0x3376df83543f,0x29419c25485e,0x337027db55d7,0x337d533402ff,0x29419c27d2a1,0x33702b1c7a86,0x33702be7b09f,0x33706be1d985,0x2941a03428a5,0x33769f90c6ff,0x3376df951285,0x29419c24bfcc,0x29419c24c067,0x29419c24c00f,0x20465f4875,0x3370270168b9,0x337027031ee7,0x33702701ad27,0x33702702a42f,0x3370270217ef,0x22bb62be58f56,0x2928b43fa556,0xb91cc69fe156,0x29957bbd2b19,0x29957fc9811d,0x2927d18f7151,0xb91c7dc47117,0x29419c24bfaf,0x4a93add628f56,0x6cc5fa5b2f56,0x66f4b82ab773,0x66f3edc1ed16,0x689d6e731b33,0x675ad76dfcd6,0x66dab4e8a556,0x66d9ea827519,0x66d9d238711f,0xa7bfada6128,0xb91d2bd44756,0xb6b94f9e556,0x3370d5136319,0x33702700f1b7,0xb6ab249b11b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelNA s13_T 6 s13_d_6_1 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 164 [0xb20dfb1b29b9d29a9d39acb2a69697b2,0xf9c2da3d2f989b0f930b9a44f9141411,0xc2da3d0918b3d21c3d9a41da3d29ab3d,0x392fa789caca67d88c9d4a7c3d41db3d,0x939d9d530c692bb9ab5924a02192930d,0x2903f03f211dd9d9a7c9d11d11d6a7b3,0x85d7a94d7a85d2b7e9d6975d156d4b29,0x3dc2da3d8830c693bf9097ae977dfb09,0xd95d466de9e988bf73b2a9a1c3d41db,0xd509866d00985df9d09856d1995db0db,0x880ad0adb9b977d0994da9f9]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := decSt W_tab 408 [0x67477c662b19,0x67478072811d,0x66d9d2387151,0xb91c7dc47128,0x66f39cce8353,0x66f39e08b651,0x66f3a504efe5,0x66d9d660afe3,0x33702b292ff0,0x66e04a09c643,0x33769ed24650,0xa55490c4320,0x66f39ccdbfaf,0x337027017f00,0x20465ebfaf,0x3370273133e8,0x33702700f179,0x5a9dd8b4cf128,0x66ed398646e6,0x66ed7a18e50e,0x66ed2933eb63,0x66ed2933fe59,0x66ed2924c0df,0x66ed6df3d9a3,0x66ed6df3ec99,0x66ed39537bcd,0x66ed39537bfe,0x19e2e47bfe,0x66ed3953c991,0x66ed395653d5,0x66ed2924fbd3,0x29419c250be0,0x66ed39748be5,0x66ed294333e3,0x66f39cec43df,0x29419c4343f0,0x66ed2d4f9043,0x29419c255eb6,0x19e2e47bd7,0x29419efb3133,0x29419d623efe,0x292883ab9d56,0x2928476254be,0x2927ea2080fe,0x29419c6e7a19,0x29419c24d122,0x29421596e4dd,0x292846f2a4db,0x29419c24c0b5,0x2941edcab75b,0x29d0a8091773,0x2942b781b776,0x2942b781b911,0x29419c24c02b,0x3533c32c5f4f,0x2941ed629326,0x29421187f1a3,0x294211880499,0x29419c24d10d,0x342b3d18e0d7,0x2941ed18ed3b,0x2941ed18fe96,0x33f12c29db17,0x2a5d7d42bb3e,0x2941b87b19a5,0x29424a34a716,0x29419c275b37,0x339d50a06121,0x29a9f212b916,0x29a9f212c103,0x1a245ba75b,0x2aeb6e3c6873,0x2aeb6dca1b36,0x2aeb6dca1cd1,0x2aeb6dbadf57,0x2927e9d6da2b,0x2da16468b594f,0x29a94c18fb0e,0x29e2e7b68b63,0x29e2e7b69e59,0x29e2e7a760df,0x2927e9d6eb0d,0x13480975dead7,0x2927ecad4b33,0x2927eb1458fe,0x29a8d6c4fcfb,0x29a8d6c50e56,0x29a8d6b85b1f,0xd7f59662f517,0x2c2791262b3e,0x19ef0c09a5,0x2927e9d9b011,0x2927d18fac17,0xa7bfada9c0f,0x2927e9f55919,0x2927d1ab551f,0xa7bfaf64517,0x2a3d3af56cd6,0x2927d5b7afe7,0xa7bff029fdf,0x2927e9d97537,0x2927d18f7416,0x2927d1ab63bc,0x2927d5b7b98f,0xa55490c496f,0x2954fb2ee121,0xa7bfb0a9256,0x524f9f26bcb9,0x33a568e121,0x2ad812bfaf56,0x2942421c0c99,0x2a30539420db,0x2bb3d76cae156,0x1b194c198af56,0x3478a9082b19,0x33702700f1a5,0x1afe48068711b,0x3478a9335959,0x1afe4c943f2db,0x33706fdf3811,0xac966c75c13,0x33706ffae119,0x3370271cd552,0xac966e3051b,0x33702b29301a,0xac96aef5fe3,0xa55490c9abb,0x2a5d8d625e99,0x2a5d8d64e8dd,0x2927d190a31b,0x337027022317,0x29419c27d901,0x2927d18fef03,0x337027016eff,0x29419c276ca1,0x2941a4b9eb25,0x2927d615ab23,0x33702b872b1f,0x292e49bec183,0x33769f30417f,0xa55496a3e4f,0x337027012c19,0x29419c258356,0x29419d5fbb19,0x2941d0cf4fe5,0x2928022b0fe3,0x3370579c8fdf,0x292e75d42643,0x3376cb45a63f,0xa55757fa30f,0x29419c24dd96,0x337027312717,0x3370271cd521,0x337028394c4f,0x33721cfa911f,0x2934e984d503,0x337d3ef654ff,0xa5be93051cf,0x29419c578c51,0x337077f7a11f,0x337077f7a919,0x337057a42b85,0x33702b292fe9,0x14a43eabfacf,0x3376eba0b91d,0xa5595dab91b,0xa55490c4319,0x29419c26871b,0x337027312269,0x33702700f147,0x337029d7530f,0x3370e9511117,0x337029903416,0x3370277d55d6,0x3370e9511121,0x29957bbb0073,0x29957bbb61ab,0x29419c2591ae,0x2927d2dea893,0x33702850288f,0x29957bbaca46,0x2927d1ed5b09,0xb91c7e225acf,0x22b829ecbeb66,0x22b829ecbdd2d,0x2928b43fb3a3,0xb91cc69fefa3,0x67477c639da3,0x29957bba9da6,0x29957bba8f6d,0x29957bd3f5d1,0x29957fe04bd5,0x2927d1a63c09,0xb91c7ddb3bcf,0x29419c24bff8,0x29419c25b4bb,0x66da8454aba3,0x4a9075048eb66,0x4a9075048dd2d,0x66f515467173,0x66d9ea7fe7d0,0x6931d2a38b33,0x66dab4e8b3a3,0x66d9ea7fe7a6,0x66d9ea7fd96d,0x66d9d24f3bd7,0xa7bfaf12be0,0xb91d2bd455a3,0xb6b94f9f3a3,0x3370d510d5a6,0x3370d510c76d,0x33702717bc6f,0xb6ab2607bd3,0x67477c639da6,0x67477c638f6d,0x67477c7cf5d1,0x674780894bd5,0x66d9d24f3c09,0xb91c7ddb3be0,0x66f39ce725e8,0x66f39ce72ab0,0x66f39ccdcdb0,0x66f39ccdcdc9,0x33702717c0a9,0x66f39ccdc435,0x66f39ce72a99,0x66f3a0f3809d,0x66d9d24f409b,0x33702717c0a8,0x33702717bc78,0x66f39cd07fd9,0x337027011668,0x66f39ccdbff8,0x66f39cd07fc1,0x66f3a0dcd5c5,0x66d9d23895c3,0x3370270115d0,0x66f39ce78bcb,0x33704f7c4530,0x66e06e5cdb83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelNA s13_T 6 s13_d_6_2 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 192 [0x80b3b97d0b8823f8b01ed2b2ed8882ed,0x9163f0188853f58853f64ed1ba7d888,0xd6ed69e9299b392873f88801c8347336,0x3d86dd3d7edd3d76d2ed3d70add3d3d3,0x259aed88889ed186d0b7ed69b93476dd,0xda7d9edfb6b3592986db3f823976dbed,0x4d5b36a2ad8b39ded0b8ced88ced44be,0x10deed810d20dd3fb93ad3ad20b79294,0xb90b881ad40b3b8ed83d88e3f10d1fed,0x1b90b88881b44da9880bced5a8b39f3f,0xe30c111c7d88e30c4ad18c30c8b7d0b9,0x1fdd7d004ad0081fd040c18]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := decSt W_tab 408 [0x3376c3255b90,0xa556d5f5860,0x66f39cceb4bb,0x33702717da28,0x337028880a20,0x337028881863,0x33702717bc31,0x5a9dd8b63bbe0,0x22b5be8d5b1a6,0x22b5be8d57d88,0x22b5c1d75d976,0x66ed39537bec,0x66f39ccdcda6,0x66f39ccdbf6d,0x33702717bbe0,0x4a8e09a52b1a6,0x4a8e09a527d88,0x2928b43fd9e3,0x29957bbac3e6,0x29957bba8fc8,0x29957c10ebd1,0x2995801d41d5,0x2927d1e33209,0xb91c7e1831cf,0x292883abd1e3,0x29957bbac3e3,0x29462e0f4973,0x30705f6acb33,0x2927e9d70de6,0x2927d1e331d7,0xa7bfb2e21cf,0x29419c7b20b0,0x29419c24f3f0,0x29419c24c490,0x29419c7b2099,0x2941a087769d,0x2927d1e3369b,0x33702754b697,0x2927d19026cb,0x33702701a6c7,0x3370b0a4551f,0x292ecedbeb83,0x3377244d6b7f,0xa55ce87684f,0x4a8e0cef2d976,0x66f0e0751576,0x66f4cc686573,0x16824479226db,0x3e5824318c6db,0x66ed6e26a4db,0x66ed398646de,0x66f3edc1ed0f,0x2941ed18ed20,0x66f39cce6b6b,0x16824475f5b76,0x16824475f5d11,0x3e58242e5fb76,0x3e58242e5fd11,0x66ed39654340,0x66ed39c0b29b,0x66ed39537d2f,0x66f39ccdbf93,0x29419c24bfba,0x41c090da90f2c0,0x66f39d400af3,0x29419d4b62b3,0x66ed29343489,0x66d9ea802107,0x2927e9d72118,0x68bdb0c06b33,0x168248824c503,0x66ed7a1934b3,0x3e58283ab6503,0x66ed7a18e506,0x66ed7a18dd17,0x675ad76dfccf,0x29a8d6c4fce0,0x66d9ea80856b,0x16824373fcb36,0x16824373fccd1,0x1682437308f57,0x66f0e481c4b3,0x66ed29b2ebb6,0x66ed29b2ed51,0x66ed2924b06b,0x2928b43fa54e,0x19d343ebb6,0x19d343ed51,0x75e79a54f,0x3e58232c66b36,0x3e58232c66cd1,0x3e58232b72f57,0x66ed457b0958,0x66ed457b0e20,0x4094e04d40,0x66ed2933eb49,0x66ed2933f199,0x66ed2924b41f,0x66d9ea7fde17,0x2927e9d6de28,0x66edd7349f03,0x66ed29274327,0x66d9ea826d1f,0x2927e9d96d30,0x66ed2933ecef,0x66d9ea7fd993,0x2927e9d6d9ba,0x41979cae6a62c0,0x66ed29274ccf,0x66d9d23872f3,0x2927d18f731a,0x66ed2924afba,0x19d2b5afba,0x66d9d23872af,0x2927d18f72c0,0x66da88702f33,0x2929a7330933,0x19d3dc52b3,0x19ef0c09b1,0x29957be84636,0x29957be847d1,0x29281a6ae189,0x29957c27c676,0x29957c27c811,0x29287f9f4789,0x66ed39c33e80,0x2928b44077ab,0x2f1a6dc8cfb3,0x2928802d83b6,0x2928802d8551,0x29287f9f486b,0x29424e438758,0x29424e438c20,0x29419c91fcd9,0x29419c24c4b7,0x29287f9f4c1b,0x3370d510cc17,0x29419c2753bf,0x29287fa1db23,0x3370d5135b1f,0x2927d19064f3,0xb6ab249ac4f,0x2941e0f3efd9,0x2941e0f67a1d,0x33ddd12c1417,0x2941e0f90925,0x33ddd12ea31f,0x33ddd53aff7f,0x66ed704b4adb,0x29957bba8f61,0x66ed6df3d980,0x66ed6df3d989,0x29957bba9429,0x66ed6df3dfd9,0x66ed6df66a1d,0x66ed2924b451,0x67477c639417,0x29957bba9428,0x6856baef5b11,0x610c47d775b11,0x66ed6df8f925,0x66ed29274359,0x67477c66231f,0x29957bbd2330,0x66ed2d339fb9,0x29957bbaad93,0x29957bbb7993,0x29957cffadb3,0x2a5dc202a976,0x2a5dc202ab11,0x2a5dc2053555,0x66ed6df3d976,0x66ed6df3db11,0x307d8b7cd976,0x29957bba8f68,0x29957bba8f58,0x29957bbd1e59,0x29957fc9745d,0x2927d18f6491,0xb91c7dc46457,0x29957bba9430,0x29957bba9420,0x29957bba9419,0x1a1784dfd9,0x1a17876a1d,0x19d2b5b451,0x29957bba9417,0x7425f49417,0x29957bbaf54b,0x2927d18f6959,0xb91c7dc4691f,0x29957c5fa991,0x32616e048b11,0x2690e1e1edb11,0x1a1789f925,0x19d2b84359,0x29957bbd231f,0x7425f7231f,0x19d6c49fb9,0x742a037f7f,0x19d2b5b02c,0x67bc9c25f,0xb91c7df4a24f,0xb91de60bbb4f,0x68a3f23bbb76,0x66ed395391c9,0x66ed2924c40b,0x66f39ccdd407,0x29419c24d418,0x66ed3953b9a1,0x66ed395643e5,0x66f39ccdfbdf,0x29419c24fbf0,0x66ed3953a021,0x66ed39562a65,0x66ed2924d263,0x29419c24e270,0x29419c2f0b61,0x33702708a15f,0x6856864efb76,0x610c448d6fb76,0x6856864f01d9,0x610c448d701d9,0x66ed396039e5,0x66ed292ee1e3,0x66f39cd7f1df,0x29419c2ef1f0,0x66ed2d3b3e43,0x66f3a0e44e3f,0x2941a03b4e50,0x66d9d2400b0f,0x2927d1970b20,0x66f39ccdc431,0x3370270884c0,0x29419c24c4fe,0x29419c24c479,0x2caf0df54428,0x66f39cce782b,0x19e44d2af3,0x66f39cd05339]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelNA s13_T 6 s13_d_6_3 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 382 [0x40c8191b98bb7d83bc7d196fbf0b5ad0,0xaf9322ea6ad011340cb9240c46ad5931,0xfd67d4b57ad2ca2fd27b9ac9d34ab072,0x2267d88883fd69fb6946d2a75d067d82,0xd829a4a4d188ad292bb91cf39f924f38,0xf7d29bf99bf9badc2de7db9b5d8c2daa,0x12a54d5b9af7d25b9a41d5b9aa6d9bf9,0xd444e7deb4b9b5d34b6d12a8a6d212a1,0x39f7dcad888cad14b8ab7b4ad24f44ba,0xcf39a3fd18d8ead6aa6d08d50d6fddad,0xca59ca28d2ca54f792ca834f2954d5a2,0xbdb5d7fdcab9cab97fd67d854f67d1cf,0x8fd8fdb5d1bdad1b5db5d43f0eb5d690,0x9699fd1e15fd691b5fd2a44fd64f220d,0x9ad97d41695b833110d111b5d1bead16,0x7d590969aad09693bf914b1bfad11c7d,0xd4a8989aad8b254d77a6d89898bad40e,0xeac2d88bfd1bea8badafde7d62fa771b,0xb0b3bd6eaa6d1b0b2bd2ea881bbfdb9,0x64a54d1b7b2bd24a888bbfdb9841d888,0xb91b5b4bd6b912b5bc5d2b9b90b7b3bd,0x8d40bcad0afd085bc6d62097bb95bb4d,0x4bdc0dd93bdd9bfd884f99f94cf00891,0x494cf793cfa4ffad8999894daf9dac0d,0x69b79]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := decSt W_tab 408 [0x66f39df6ee91,0x66ed39548409,0x685686500409,0x269144cfb5330,0x66ed3abc2c91,0x66f04eb8ff11,0x19e44d2c91,0x1cf849ff11,0x610caac53d31f,0x66ed314f3303,0x66f3a4f842ff,0x2941a44f4310,0x66d9d653ffcf,0x2927d5aaffe0,0x66ed39539b59,0x66f39d0095df,0x33702b1c7985,0x33702b1c7980,0x29419c5795f0,0x29419c275381,0x2caf0df7d330,0x15dbb9f745330,0x66e04a0738cf,0x292e495e38e0,0x33702a9ffccf,0x1b43184160,0x3370276679a0,0x2046c6e3a0,0x29419d623ef6,0x29419c24c06d,0x33722104534f,0x85096f9aafb76,0x337027bcdad7,0x292b137a7a73,0x2929d5b6bd33,0x29419d675376,0x29419c24c0b9,0x2929d3ab7f53,0x3372291cff4f,0x29419c24c582,0x29419c24c4ff,0x2927d243bc1b,0x337027b53c17,0x2927d190d7b3,0xa56685c2c4f,0x2927d1901543,0x33702701953f,0xee6edb660fb76,0x2927d197b403,0x3370270933ff,0x29419c268f16,0x29419c8d1e86,0xa55dec05f0f,0x29419c24c4e1,0x337027088579,0x2941a0919aff,0x29419c2690ab,0x337027032ba7,0x3377347f066f,0x337029e6908f,0x29419fd31873,0x29419dc2c476,0x29419c24c0be,0x2944340bd755,0x3372bad9174f,0x2941a109015d,0x337027d64157,0x3377f2c28d7f,0x2954fb6e4fd8,0x2954fb6e54a0,0xa7bfb19d497,0x2954fb6e4fd9,0x5250043f31f9,0xf100f0c26fb76,0x2941a03c6395,0x33702709a38f,0x29419c8d0b66,0x337703f25a3f,0x3370270885d0,0x33702ab44ecf,0x292883ab9d88,0x2928476254f0,0x29419c2520d2,0x292846f2f48b,0x2927d1a63ccf,0x292883ac0e73,0x22b5bd91680a3,0x292b9504d7a3,0x292dc00ea0a3,0x25eb2df0e2ba3,0xaca18e35ba3,0x292883ababa6,0x292883ab9d6d,0x292883c503d1,0x2927d1a63cf1,0x2a4a265e0bd5,0xb7126098bcf,0x2928494f1933,0x292884fff933,0x2929f25e5f33,0x29419d791b36,0x29419c24c0c2,0x2929f001d953,0x33724573594f,0x2928476254b6,0x292847625651,0x292846f29471,0x292883ab9d9a,0x29ea117b7d55,0xb111126fd4f,0x29281adaa2b3,0x292883ab9d4e,0x19d32570b6,0x19d3257251,0x1a88e0cd55,0x292883ab9d4f,0x72de59d4f,0x29464e71f973,0x2927ea208120,0x30a3fcb34b33,0x2927ea2080f6,0x2927e9d6d99a,0x292846f29357,0xa7c703d834f,0x29419c6e6700,0x29419c6e6719,0x29419c6e6d59,0x29419c24c462,0x29421596d81d,0x292846f2981b,0x33709c641817,0x29419c27536a,0x33709c66a71f,0x29419c25e672,0x29419c24c050,0x32ae95221f9a,0x2941a0341d7d,0x2927d18fdd7b,0x337027015d77,0x29e95f5f4f83,0x3431b4d0cf7f,0xb105f0acc4f,0x292b137a17a3,0x29419c3e2644,0x22b624c692aa9,0x29419c3e2b0c,0x22b5be8d581f5,0x22b624c692a97,0x19e2e47e11,0x29d10524d173,0x2943149d7176,0x29419c24c073,0x35c8275ccf4f,0x2941b87b19d8,0x339d50b72bd9,0x2927ec9b8373,0x3efb74983e7a3,0x2b80474e8173,0x2b7fd26cd873,0x2b7fd1fa8b36,0x2b7fd1eb4f57,0x2927e9d6da73,0x3c695f3bdd94f,0x2954fb45abd8,0xa7bfaf12be1,0x2927e9d6de70,0x2927e9f044b0,0x2954fb45b0a0,0xa7bfaf130a9,0x2927e9d6de35,0x2927d1a6409f,0xa7bfaf13097,0x19ef0c09d8,0x2927d18f95c7,0x2927d18f73d4,0x2927fa0acecf,0xa556d5f5eaf,0x2954fb45abd9,0xa7bfaf14a13,0x524fc379d1f9,0x33a57fabd9,0x2ad812bfbda3,0x2bb3d76caefa3,0x1b194c198bda3,0x3478a9059da6,0x3478a9058f6d,0x33702717bc5d,0x1afe4807f3bd3,0x33706ff5ccb0,0x33702717c0e8,0x33706fdc6635,0x33702717c0d2,0xac966ddf09b,0xac966c745c3,0xa556d5faffb,0x2927d18ff3cb,0x33704f7c5eb8,0x2927fa0ae9cb,0x33704f7c69c7,0x33704f7c5ea1,0x3376c3256ea5,0xa556d5f6ea3,0x29419c25e626,0x29419c3e8bce,0x33702717da16,0x29419dffbad0,0x29419c2f7c89,0x2941a03bd28d,0x2927d197928b,0x337027091287,0x29419dffca80,0x33731c0135b9,0x29419c8cf1e6,0x2e4784e4acda6,0x2e4784e642ab0,0x2e471ead08b66,0x29419c3e3aa0,0x33704f83fd78,0x29419c2f16a5,0x2941c8b6c88d,0x2927fa12888b,0x33704f840887,0x3373711da0a9,0x33702708a17d,0x33704f83fd61,0x3376c32d0d65,0xa556d670d63,0x29419c3e2ab1,0x29419c2f1e99,0x29419c24c431,0x29419c24c4a0,0x29419c2f1e81,0x2941a03b7485,0x2927d1973483,0x33702708b47f,0x2690de97e8b66,0x33704f83e3df,0x292e6dbb7a43,0x3376c32cfa3f,0xa556d66f70f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelNA s13_T 6 s13_d_6_4 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 294 [0x7994f8796bd740c7984f49794a1bdcfd,0x9e982d9b19abeb31d48d31d86bdb4fdb,0xedc4f2b19fd171d1d16b9b0defd44f74,0x8b01091663b6181b1ba4f1104fe61c13,0xb72bb97b251902a6969f92939091171c,0x940cb97cf8c4db94a029e9376a6aba82,0x29a87bdf9d4f2f969692a69697b2b9b9,0xa868d22a9bdb941d7bd2b98bd5b9ad4f,0x9d4fabd12bb988a71c4f9abd59599bd2,0x99bdcb8b2fa0bbbd698bd768d897bd8,0x335b1a94995e929e71c1929e71cb7db9,0x982e40c794398c40c4b40c142592a40c,0x3944150c34adabd34129050cffdf40c6,0xbd350c50d250ccbd150c44f4f4394f4f,0xbd29ebd79cbd329fb69597979450c6ad,0xd33750c20dd4db95a2650cb905f550ce,0x329ffd2983d330b329d5d12929850ce4,0xc97319689006b44394b9b9d4d2929dbd,0xcbd08989447b99c989400f4f099]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := decSt W_tab 408 [0x33704f83e0c9,0x33702717c0a1,0x29419c3e955b,0x2927d36547d3,0x29419cd9172d,0x2927d5f21ee9,0x2927d190404b,0x292e499b3203,0x3370501ecb8f,0x33704fac7e51,0x14de2315d8cf,0x3376c3558e55,0xa556d8f8e53,0xa556d5f5859,0x33702717bbff,0x3370502e090f,0x3370271809e3,0x33702701a067,0x22c1d76a55b89,0x15db53bf77bec,0x22b5be8d5bcce,0x337027093f27,0x3370270884c9,0x2941edd76a9b,0x2941ed62931e,0x2941ed18ed45,0x33f1a18a730f,0x29421187f1de,0x16805247de573,0x29421199b940,0x294211f5289b,0x29419c25683e,0x3370280e1e0f,0x3e589d5fae573,0x2942cbbf6576,0x2942cbbf6711,0x29421187f189,0x29421187f7d9,0x29419c24c44d,0x342b3d18d417,0x29419c275355,0x342b3d1b631f,0x41c090da913bff,0x337027013bff,0x29421187f186,0x342b3d18ed97,0x2941ed18ed76,0x167fd919bc6de,0x1680445d76d0f,0x2941ed18ed7b,0x2941edb6655b,0x2941ed2ab4d8,0x2941edb6655e,0x2941ed2ab9a0,0x33f12c368197,0x2941ed19332b,0x2941ed2ab4d9,0x33f12c998c8f,0x33f1488029f9,0x2941ed18ed21,0x15db53c2a46db,0x33f12c29ce57,0x2941ed18f1e9,0x15db53c2a46de,0x2941ed18f1d7,0x209752f1d7,0x2941ed18ed25,0x2941ed190b53,0x33f12c29d005,0x33f12c5a0c4f,0x29437dde2d76,0x29437dde2f11,0x29419c24c075,0x366fe6886f4f,0x29419ca64ed9,0x3370f5737c17,0x19e4523ddb,0x3370f5760b1f,0x167fd91d6329b,0x29419f1ec0b3,0x29419c256b6e,0x33702813328f,0x167fdea785f76,0x167fdea786111,0x16803f4e33f61,0x29419c24c01b,0x16803f4e34429,0x29419c24c4e3,0x167fd916901d9,0x16803f4e34417,0x29419c24c483,0x16803f4e5d31f,0x29419c27538b,0x16803f4e35d93,0x29419c269d6b,0x2a5d7d42bb36,0x2a5d7d42bcd1,0x2927e9d6d9dc,0x1f7deeeca594f,0x29cfa9027958,0x29cfa9027e20,0x29cf8cbb6199,0x115a797095e17,0x115a7970bed1f,0x294417b2f173,0x2954fb2f0c28,0x2954fb2ee4ac,0x2941b87db849,0x2941a033b44f,0x339d50a06447,0x2944f24d1573,0x29419c343c8b,0x2942f0403333,0x29424a34a70e,0x29419c274e77,0x294417b2f176,0x2941b87b2e20,0xc35ff59ac7b76,0x15db53bf77bdc,0x29419c2f8fa9,0x3370270925a7,0x29429730cf40,0x2954fb36836c,0x3d0f19814c336,0x2954fb36aae8,0x15db53c094340,0x2941b8855709,0x2941a03b530f,0x339d50a80307,0x580cf8c826b36,0x15db52bd7eb59,0x2927e9e13ee1,0xa7bfae22adf,0x2944f24d1576,0x29419c343c8e,0x2942f0403336,0x29424a34af06,0x19e351b29e,0x29419c2ef1e7,0x33703f528bdf,0x29419c24c437,0x19e2e481f7,0x29419c24c45b,0x33702708916f,0x29419c970af6,0x2941b87b1e21,0x337027088551,0x3370dd297817,0x339d50a7f4b9,0xa7bfae1f4e1,0x34859066eccf,0x29424a34a839,0x29424d3b5a1b,0x29424a34a70f,0x20f46ea70f,0x29419c275363,0x33702b1c862f,0x29419c970c91,0x2941b87dad29,0x33702b1c7a11,0x3370dd2c071f,0x339d54bbe979,0xa7bfef5e9a1,0x29419c259013,0x3370270118ef,0x29419d74086f,0x88e48fa53fd2f,0x29419c2782ef,0x20466182ef,0x29419c256373,0x19e2e47bda,0x2941a033b2b9,0x33769ed4c6f9,0x29419de653f3,0x2941b87b197f,0x29419de8de33,0x29419c33fb68,0x2941b87b6763,0x3372f385cb4f,0x339d50a0a26f,0x3372f792214f,0x3370288d1e8f,0x20465fb7ef,0x349907a93959,0x33703f48adc7,0x20465f13c7,0x33702941764f,0x339d511cc5cf,0xa7bfbef2ccf,0x3efca8837eb36,0x3efca8837ecd1,0x3efb7498592c3,0x2784ad8cb36,0x2784ad8ccd1,0x69410d9f6,0x2927d29c9e38,0x2b0bb0082f78,0x29e2e7aa2149,0x2927d18fa77d,0x134807f16a747,0x2927ea4bb599,0xa7bfb4ca197,0x19d2c5feeb,0x1a80c59738,0xa7bff58fc5f,0x2927e9d6d9b0,0x292887b7f378,0x2954fb2f1751,0xa7bfadaf087,0x69410d9b0,0xa7bfb4ca345,0xb77999c0747,0x524f9f7d1939,0x167fdd278031b,0x29aa06506f03,0x29a94c18fb06,0x29a8d6c4fd05,0xd8b094400ccf,0x2927e9d7823e,0x2927d29c9e17,0xa7bfbe78e0f,0x29e2e7b68b9e,0x169ce08d5eb33,0x3e752ba52eb33,0x2b0bb0176b36,0x2b0bb0176cd1,0x2b0bb0082f57,0x2927e9d6dac4,0x30d7ff1c2d94f,0x29e303fda958,0x29e303fdae20,0x1a482aa940,0x29e2e7b68b49,0x29e2e7b69199,0x29e2e7a7541f,0x2927e9d6de4d,0x13480975dde17,0x29e395b73f03,0x29e2e7a9e327,0x2927e9d96d55]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelNA s13_T 6 s13_d_6_5 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 401 [0x2939950c73d5d19e4d197d7d6dbd99c9,0x7372a29397b273678d273f78d297b4b3,0x5f29e929e99cf37378fbd9b39d9f9fbd,0xd0cd13b0b9b19830d80d89930d80d81,0x9e6d297b4b331cd1cde3d8790cd791b3,0x929296a7b393944bae6d85b110939a4f,0x3cdf931dd9d7692cd59097439f4d0081,0x4c939c9d900f00439fbd30d83cd3a499,0xd4cd25f9925fd9f94b33939d9d90800f,0x98acf0acff9210c239f9210cc1d4cdc1,0x91c11d6ada71d6ada991c30dc9893948,0x1c7376ba935fe92a2925f32929e903fa,0x922a2a61d88d261d88d229e929e988c9,0x9088d5a5ca05d1b891c0eca2af6dacf2,0xbcf55f211a95f91c1a9509d6d8eb6981,0xc53d45f8b053dc953d59cf65f65f091,0x4f910f24f94f941430b9a44f91090916,0x212a111ccf0b9a10f20b9a87d0b9a75f,0xb220f79793db80d4b10f88dcf12a875f,0x898d211d5cd9a11d30f3fdab9a95f79c,0x1298911d56d894fd113f14f56d40b95f,0x2a2b85f213f8b13f2a8b5f94d53d840f,0x8d291b6cda8d60f94da8d2b40f53d13f,0x934b8d1b94d5f2973907d3b8dd3dd3db,0x70f88870fe0db6d807d3e4eb417cd7bb,0x75b36a8d8d8950dc8d39]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := decSt W_tab 408 [0x1348097606d1f,0x2927d18f72e5,0x134807f1672af,0x2ab7d0725f85,0x2927e9d6dac5,0x41979cae6aabff,0xa7bfadaabff,0x29e2e7b68b46,0x29e303fda959,0x30de0da4db33,0x13480975df797,0x134ada8b5d5f9,0xc54c50b2d594f,0x2927ed9c0eb3,0x2927eb1458f6,0x2927e9d6da6d,0xa7df4ddc34f,0x85096e98b6b36,0x2ab7d072d53b,0x2954fbeac618,0x2ab7d072d53e,0x2954fbeacae0,0xa7bfb964ad7,0x2927e9d8417b,0x2954fbeac619,0xa7bfd185c0f,0x5250ca9ba7f9,0x29a8d6c4fd36,0x167fdd22e6506,0x1686b2f837ccf,0x29a8d6c4fd3b,0x29a9d1b01103,0x29a8f30ea860,0x1a23bba4d8,0x29a8d6c4fce1,0x15db57cbce503,0x29a8d6b84e5f,0xd7f59662e857,0x29a9d1b01106,0x1a23bba9a0,0x29a8d6c501a9,0x15db57cbce506,0x1a23a9e1df,0x29a8d6c50197,0x8780ff0197,0x29a8d6b85caf,0x8780f25caf,0x29a8d6c4fce5,0x29a8d6c51b13,0x29a8d7281483,0x29a8f30ea9f9,0x1a23bba4d9,0xd7f59662ea05,0xd7f59693264f,0xd7f63450b0cf,0x879d48a9f9,0x2c2791262b36,0x2c2791262cd1,0x2927e9d6da75,0x4d1eea144d94f,0x2928a001f7b6,0x167fd81bbb876,0x167fd81bbba11,0x2ab7d0f3e873,0x2955c9a16758,0x2ab7d0f3e876,0x2955c9a16c20,0x2927ea5868d9,0xa7cc94cec17,0x1c19a38d03,0xa7cc94f7b1f,0x2955c9a16759,0x5398a5aca5f9,0x2927e9da0e19,0x2927d1900a1f,0xa7bfadafa17,0x2927ecd0dab3,0x2927e9d7856e,0x2927d2a1b297,0xa7bfbeca28f,0x167fd9d908958,0x167ea42955961,0x2927e9d6da1b,0x167fd9d908e20,0x167ea42955e29,0x2927e9d6dee3,0x167fd81497199,0x167fd813a341f,0x167ea42955e17,0x2927e9d6de83,0x167fe2f4a1f03,0x167fd813cc327,0x167ea4297ed1f,0x2927e9d96d8b,0x167fd813a2f93,0x167ea2a4df2af,0x2927d18f731b,0x167ea42957793,0xe1f084f959,0x2927e9d8b76b,0x2954fb2ee460,0x2d1cbc3e8b33,0x2927d18f8dcf,0xa7bfada7dc7,0x30e4814deb33,0x2ab7d0819cd1,0x2ab7d0725f57,0x287d39aff594f,0x2954fb2ef2a8,0x2954ff42d909,0x292e494c790f,0x524f9f127907,0x2954fb2ee4b5,0x2954fb2ee498,0x264fc029d33,0x19ef0ea849,0x2954fb2ee44f,0x19d6c4a44f,0x2954fb2ee447,0x33a568e447,0x2e7921e7eb33,0x2927e9d986a1,0x2927d18f82a7,0xa7bfada729f,0x19d2c52c8b,0x1b26d12333,0x15db52bd7ecd1,0x15db52bc8af57,0x2a3d3af56cce,0x2927d5a35de7,0xa7bfeee4ddf,0x2927e9d96877,0x2927d19711bc,0x2927d5a3678f,0xa5548f7f76f,0x2927e9d6f796,0x2954fb2ed461,0xa7bfae1f4c5,0xa7bfb0a9717,0x524f9f126ab9,0x2d1cbc3e8b36,0x2e471dab0eb36,0x2954fb368320,0x19ef0c1e20,0x2927d1972c8f,0xa7bfae21c87,0xc35ff498ceb36,0x15db52bd7eb9c,0x2927e9e1a9a9,0xa7bfae295a7,0x1acdc1bf40,0x2ab7d0819b49,0x2927e9d8846e,0x30e4814deb36,0x2ab7d081a199,0x2ab7d072641f,0x287d39aff5e17,0x2954fb368375,0x2954fb368358,0x264fc029d36,0x2954fb369168,0xdb6cb9cd40,0x19ef164709,0x2954fb36830f,0x19d6cc430f,0x2954fb368307,0x33a5708307,0x2e7921e7eb36,0x15db52bd7eb49,0x2927e9e12561,0x2927d1972167,0xa7bfae2115f,0x2927e9d7190e,0x19d2c52c8e,0x1b26d12336,0x15db52bd7f199,0x15db52bc8b41f,0x15da1ed23de17,0x1a80c59f06,0x2927e9e10be7,0x19d2bfe1e7,0x2927e9e10bdf,0x6941b0bdf,0x2927e9d6de37,0x19d2c4f1b7,0x2927e9d6de5b,0xa7bfae2016f,0x2927d19711a5,0x2927d197118f,0x19d2bfeb8f,0x2927d19711b3,0x2927d197116f,0x67bd1116f,0x2927e9d6de31,0x292887c72f36,0x2954fb3674b9,0x19ef0c0e21,0xa7bfae1f4c0,0xa7bfb544057,0xa7bfae1f4c9,0xa7bfae1f551,0xb77b1e33e17,0x33a57074b9,0x2a3d3af56df9,0x1a82873543,0x2a420d962303,0x1a80c59717,0x2a3d3af56ccf,0x11be52f6ccf,0x2927e9d96d6c,0x2927e9d96d63,0xa7bfef5f62f,0x2927d5ab067c,0x2927d5ab0673,0x2927d5ab062f,0x67fe5062f,0x2927e9d96d35,0x2927ea09a651,0x292887c730d1,0x2954ff4a6979,0x19ef0e9d29,0xa7bfef5e985,0xa7c4bd1111f,0xa7bfef5ea11,0xb77b1e5cd1f,0x33a9846979,0xa7bfadad0a7,0x2927e9d7aa13,0xa7bfada88ef,0x2927eb26226f,0x88e48ea346cef,0x2927e9d99cef,0x694139cef,0x2927e9d77dbb,0x2927e9d77d73,0x19d2c4eb9a,0xa7bfadac24f,0x292887b7f357,0x2954fb2ee2b9,0xb77999bd2af]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelNA s13_T 6 s13_d_6_6 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 841 [0xbf5f2fcf09aed8f5f59ca460c20dfa29,0x597a1760c816f190f694b7cda3f870d1,0xe98cd837746b4d9a0f77741297439a0f,0x373390b72a7299cd397b23d3d8cd29e9,0x1d46f81df30df3946f4b324f3907d36f,0x939b0f392df3df39d9d92dff980d0dfc,0xc1d4dfc1df9d9f981bb0f39c0f394df3,0x293980dc0f6df80d8d0fc1dc1d239c1d,0x2920e61d1be92a66f61d56f80d80dd0f,0xf30b332979df2929787df3361d61dd0f,0x29e9cdfe9888e0f1e290b5df3299cdb3,0xd110939a4f9ddf290b6df0e290be0f0e,0x799a80dfd1c394e8d4e8d39ddf51d451,0xdf12969b1d0e1c0e1c8799afd1c79793,0xd60cb9c60c45931fdf2b99a32922d7ae,0xf5b3896a01f8b39444595ba4d4113e1c,0xf13e1c9cdfdf111896ffa20d86f72976,0x441bfa11f79e1c5912b5934442b18801,0x4b341821f44336feb4f0d396a8b39f0d,0xa0f1c8698bcd4b34cad70f21f7339a6f,0xd46fdf5dacd5abb50d81f1cfacbc8df,0xe5f43d7a816a4f1c108d1413bbcd50d4,0x1c791e45f1c4441b93592bccd6a1a4bb,0xb6f1c7f1c31487f1c486b31df59146f,0xcdf94b11f80dccdc1dbcd395cd2b9e1c,0x41ffcd3f1cdcd2f1cecd21f1cecd50dd,0x1ad8b6f17b4f1cf8d1b80d2ad13951f1,0x9f4f393948c6f3a4391e4d6f4392bf8d,0xdf80d402c461f6a202c50d8202c39793,0x2cd9e6f17f44502c07f48e6f44502c2,0xb0f2e48827f4443df444da07fc0df6fa,0x8be6f27fd947f393948809d4491f481f,0x7fc0d4dff6fc0d612cd8d898a1f39394,0xf18dfad3ba1f50d5b4db202c37fc1d85,0x942bb1f6a4b4c0f3b61f5b80d86b3b71,0xc4e1f48d1f1e4c12c491f1e481f6a8b3,0x7d0b1bbb1ddeb09d3997f4829d1e4fc1,0x39d9b393ddf93939d339fb8b17f1bbb1,0xd80d84ddbb5af939c1da1f1bd94cdc1d,0xc1ddcd9b480d4dd297b39b1f80d3dd59,0xdab7f44b7fdcd7b239dcdaba02cdcd39,0xcd812c210cf9f9dcddcd50d57fc0dd0f,0xcc7fd7ffcdd22c50d8c7fdcd2f939dd,0xe7fbaf22c4fcd4dd2a6af9fcd67fda37,0x13a01fdbd5df2dd46aba3939f7ffad6a,0x8732c80d869d6a85dd819d08f6a3b49d,0xd16a6a6df0b0b5ddda6dd80d18f19dda,0x338f7979f1fa7f797930f28f311d3b59,0xc2987dd25a39d35af1f5b31b731de32c,0xb32be32c32a297dd3dd338f2998d142,0xde988d61d542c61d48f5a342c5a7dde9,0x842c3297858f3cb61d4dd2a295a61d61,0x9a42c2948f49d8376f44d29042c32978,0x9142c2b8dd29e98152c29e9888888dd2,0x6d352c79792f6dab15921542c59d1292,0xca8f6d2ab7f292f6d2af6d2961d452cf,0xc05dca242cf22c05d05dca05dca5905d,0x86f56f1b352cfa5a69fa22f1552c8552,0xb0d89dd]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := decSt W_tab 408 [0x524f9f2946f9,0xf6251a7842f57,0x2927d18f993c,0x19d2b8733c,0x2927d18fd29c,0xa55490f41a7,0x2927d2dc1e57,0x88e48ea252f57,0xa55490ef9ef,0x2927d5ba6afc,0x2929e7ebcacf,0x2927d5ba6b14,0x88e48ea27cccf,0x2a3d3ae8cccf,0x2927d5ba69ef,0x67ff469ef,0x2927d29512b3,0x2927d294ff57,0x19d2b6537f,0xa55490f334f,0x2927d18f72c5,0x2927d1bfa257,0x2927d18f72c9,0x292e496346f9,0x19d6c4a2b9,0xa55490ec75b,0xa55490ec705,0xa5595dabaaf,0xa55490ec709,0xcf39d46f9,0x292a9e238733,0x2954fb5f1259,0x2954fb2f226f,0x2954fb5f127f,0x19ef0c097f,0x2927e9d748db,0x292aa22fdd33,0x2a50b237b959,0x2927e9d72dc7,0x292887c72f68,0x19d2c4eb68,0x2a53199a0533,0x2954fbab45cf,0x19ef85f54f,0x2954fbab45d9,0x19ef0c5763,0x19ef85f559,0x2d29bfd7c959,0xecb550f794f,0xa7bfb0a9265,0x33a568e5f5,0xa7bfb0a9269,0xb77b1e35793,0x524febf52df9,0xa7bfadae88f,0x524febf57a6f,0x33a569226f,0xa7bfb8c1d0f,0xed1c8b8894f,0x33a568e5f9,0xa7bfc668e8f,0x69411d1ef,0x1e37b553f55f9,0x12f5c71b959,0xa7bfadaa407,0xb77b1e38dc7,0x694112dc7,0xa7bfd1ae64f,0x1e75019e8494f,0x5250656741f9,0x33a5e545cf,0x3467b8f5f9,0x20e1b54f,0x66d690c58d5f9,0x2ad812bfaf98,0x2942421c75c9,0x2a3053948a0b,0x2ad812c02073,0x2ad812ed6636,0x2ad812ed67d1,0x29281a6ae27d,0x2ad812c09cc3,0x29419c25acc6,0x2927d309d6d3,0x3370287b56cf,0x2a3162cc0576,0x2a3162cc0711,0x2a305394107d,0x2ad812bfaf4e,0x1ae1eda576,0x1ae1eda711,0x1b6bcf9af4f,0x2942421bf999,0x2942421bffd9,0x29419c24c4a5,0x2a305394141b,0x3478a9059417,0x29419c2753ad,0x2a305396a323,0x3478a908231f,0x2927d1904843,0x1afe480686c4f,0x29281c761f33,0x2943e312b023,0x29419c27d109,0x2927d18fe70b,0x20468cb78b,0x15dbb9f9f77d1,0x15da21db7e153,0x29419c260f96,0x2947aa96dd76,0x2e4784e787636,0x29467f0601c8,0x15dbb9f9f7688,0x15db53bf77bc8,0x29419c2f6fc9,0x2927d19785cb,0x3370270905c7,0x580d60049f636,0x15dbb9f9f7659,0x15dbb9f9f7649,0x29419c52b78e,0x33706fdca10e,0x20468cb78e,0x15dbb9f9f7c99,0x15dbb9f71c452,0x15da21db7e61b,0x29419c2ef21a,0x29281a7513e3,0x33706fe693df,0x2941e90f2621,0x29419c24c501,0x2941a03ba2c1,0x2927d19762bb,0xac966cebb0f,0x33706fdc6631,0x33eabc94b4b9,0x2941e911b529,0x29419e3f3c51,0x2941a44f9781,0x2927d5ab577b,0xac96ae2afcf,0x33706fdef535,0x33eac0a8a979,0x2927d3a75253,0x29419c27201b,0x2927d190dae3,0x292e49e4d819,0xac966c71c65,0xac966c71c69,0x29419c25a996,0x33702876424f,0x2929d84611b3,0x29419d69ddb6,0x29419d69df51,0x29419c24c0ca,0x33722d29554f,0x2a5d8d624b80,0x2a5d8d6251d9,0x2a5d8d64dc1d,0x29419c24c4a4,0x1f7f8a1184417,0x2a5d8d676b25,0x29419c2753ac,0x1f7f8a11ad31f,0x2941a033b00c,0x1f7f8a5272f7f,0x32e242996b76,0x2e478b788ef76,0x15db53bf77c09,0x29419c2fd761,0x2941a03c2d65,0x337027096d5f,0x2942056330ce,0x2942056fade5,0x29419c2ef253,0x3417e227d1df,0x2941a03b4eb3,0x3417e6342e3f,0x29419c24c547,0x29419c24c502,0x115a77ec984e1,0x2941a44f4373,0x3417ea4822ff,0x29419c27540a,0x115a782dd79a1,0x29419c2724e3,0x2e4784e4abf61,0x2e471ead07d11,0x33702b56e85f,0x292e498e7ec3,0x33769efffebf,0xa554939fb8f,0x33718f4af3c7,0x3d0f19802fd11,0x2927d5bcc463,0x33702b2e445f,0xa554911578f,0x33702721eb45,0x580cf9ca1fd11,0x2941a4a084a5,0x33702b6dc49f,0x33769f16daff,0x337027616b85,0x66ed395381d9,0x66f39ccdc417,0x29419c24c428,0x269144cf8bf61,0x269144cfb6ca1,0x2941a477e0a5,0x2927d5d3a0a3,0x33702b45209f,0x292e497cb703,0x33769eee36ff,0xa55492833cf,0x3370270102b9,0x2927d1f4f993,0x33702766798f,0x19e2e47d4e,0x19e34f2b95,0x19d31dd393,0x2046c6e38f,0x29419cf79211,0x2929218cb753,0x15db53bfc9b25,0x15db52bcb4323,0x15dbb9f74531f,0x15db52fd79f83,0x29419c25782e,0x337027a37457,0x29419c24c006,0x29419d4df359,0x33712e2a5ddf,0x29419c287399,0x2934c9222503,0x337d1e93a4ff,0xa5bc8cda1cf,0x29419c275330,0x29419c579119,0x337037417b85]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelNA s13_T 6 s13_d_6_7 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 502 [0x70cb52c5a82b5d66f452c9dd1b0d32f1,0x32c11f470c3ad0e470cc52c470c5b5a4,0xd82825ab52c42f20db5d42f470cecde,0xc5a5ab9650cb9e52cb95ac52cb9f6d2,0x2a7dd2f6df6d2a42ff6d062cf6d98f57,0x62cca1e05dcaca0bdb905db5d8f6dc7f,0x8fb9462cb95a20d262c8262c05d342c1,0xdd4dd3f2b98f5bdb5a5a8662cfa20da,0xc20d8962c7b61d862c8b20d48fd22c14,0xd20d062c0b8862cb8f61d8c62cb0db62,0x6b310deed1e1e1dc8f5934542cd7f120,0xd462c58f41fa0d96fe4d7df1eedfcffb,0xc1e48df44462f53d52f18072c5935910,0x12981fed072c831c8f2e1862f84eb742,0x9a5d06f31a5d80fe1ddba8f29e7f1edf,0x1add110d662c02fa0d51f8e1cd5d9df5,0x3dd8f118171762c29f7f3129290fd317,0xd41e0f50f1e8f1d8f111a118672c1295,0x910d80b772c1e18a72c2aeb962c8ddf8,0x2919f1a62c68f0ddc72c10dadf90f7a2,0x112a11b62c2969d7912981819f11a111,0x2d782cf0f88888829f12a78ff72c212a,0xb5f1b582c7b12939f2a88f7b12f732c2,0xd7b052ca82c453dbdf53d1b49f53d82f,0xb72f1a10d1e8f11181b59f22d1782c53,0x1c62c252cd82cb6f10dcdf760c2916f2,0x8109f1d62c2918f1129382c11e91c82c,0x29296ddff1c310e29db60f292929f129,0xc2de82c26bb9698c2d2922d1e9b8f32f,0xc2a18f82c2169f9a41de82c29af82cf9,0x41792e48b269f1b77f82c9b898939e82,0xb198b08392c492c48292c3e4192c192c,0x82bf91c3d41db3dc2da3de6d13b0b6b1,0x92f79ab07979eb79898a3d3b2b21f0a9,0xb09892f890192c0e2b1bdd79401e482d,0xcdd7bdda9737f1c09182d8b01161]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_8 : List (List Nat) := decSt W_tab 408 [0x337077ff3fdf,0x14a41e494acf,0x2941a063e71d,0x3376aaf4b485,0x3376eba8563f,0x2927d1bfa71b,0xa555529a005,0xa5595e2530f,0x29419d7e3617,0x29419c25584e,0x29419c25122e,0x29419c252ede,0x29419c250d66,0x29419c256d06,0x2047b83617,0x3370270894b5,0x337027312731,0x337027f4bc57,0x33702784f957,0x337028807017,0x337027b2b1d7,0x33702702cc07,0x3370277d5a97,0x3370e9510457,0x33702815c197,0x2e4784e4ac470,0x2e471ead07b80,0x2e4784e4ac429,0x2e471ead0bcce,0x29419ffbbc76,0x2e471ead081d9,0x2e471ead30c1d,0x2e471daa1b41b,0x2e4784e4ac417,0x29419c24c503,0x2927d1b0930b,0x337027221307,0x3370377bea5f,0x292e55b380c3,0x3376ab2500bf,0xa55555efd8f,0x29419c24c504,0x337027088596,0x33702709fe67,0x33718f529287,0x29419c24c505,0x33738541e817,0x33738541e905,0x20465ec505,0x29419c24c506,0x33702708859e,0x20465ec506,0x29419c272816,0x3d0f1980301d9,0x3d0f187d4341b,0x3d0f7fb7d4417,0x29419c24ff18,0x19e2e4bcd8,0x15db53bf791c9,0x15db52bc8c40b,0x15dbb9f71d407,0x2927e1e1c663,0x33703753465f,0xa555536598f,0x337027088511,0x3370270ae8af,0x33702721eb40,0x29419c272b46,0x2941a005e576,0x580cf9ca201d9,0x580cf9ca48c1d,0x580d6001c4417,0x15db53bf7b9a1,0x15db53bfa43e5,0x15dbb9f71fbdf,0x2941b0c586a5,0x33703792c69f,0x3376ab3bdcff,0x337027088632,0x3370270aef0f,0x337027616b80,0x29419e351870,0x15db53bf7a021,0x15db53bfa2a65,0x15db52bc8d263,0x15dbb9f71e25f,0x29419c26442e,0x269144cf8c429,0x29419e931359,0x269144d030b61,0x2941b09ce2a5,0x2927e1f8a2a3,0x3370376a229f,0x292e55a1b903,0x3376ab1338ff,0xa55554d35cf,0x33702738c780,0x33702708a179,0x29419c24c456,0x29419c8ce859,0x2941a0993e5d,0x2927d1f4fe5b,0x337027667e57,0x29419c8eb356,0x29419c8f55e6,0x29419c8ce896,0x19e2e48216,0x19e34f305d,0x19d31dd85b,0x29419c8ce857,0x2046c6e857,0x29419cf796d9,0x2929218cbc1b,0x337176fe3c17,0x2945027e73d9,0x29450280fe1d,0x38db45ee7417,0x15db53c0439e5,0x15db52bd2e1e3,0x15dbb9f7bf1df,0x15db52fdf3e43,0x15dbba3884e3f,0x15da1d4e40b0f,0x15dbb9f71c421,0x33702b14dddf,0x29419c24c4ce,0x269144cf8c417,0x29419c24c435,0x29419c2ef1f9,0x337037417b89,0x29419dc04099,0x33717b14bfdf,0x29419c301259,0x269144d02f1df,0x19e7053503,0x2941b07444ff,0x205aae44ff,0x2927e1d001cf,0x68c0a01cf,0x29419c2ef1e9,0x29419c2ef211,0x337037889d9f,0x337037417b80,0x3370ed64fddf,0x337037417b79,0x337037417ba1,0x29419c2ef1df,0x292e55833acf,0xcffbd3acf,0x2941a03b4e59,0x2941a03b4e71,0x3376aaf4b480,0x3377610e143f,0x3376aaf4b489,0x3376aaf4b4a1,0x2927d1970b29,0x2927d1970b19,0xa555529a000,0xa560b48110f,0xa555529a009,0xa5555299ff9,0x29419d06d471,0x33702717c097,0x29419c9eb017,0x29419c9eb021,0x5a9dd8b5484c0,0x3370277ad200,0x33702708ae30,0x3370277ad061,0x33702709c1d7,0x337027090dbf,0x3370270af23f,0x33718f526ac9,0x3370270894b9,0x3370270a6ac7,0x3370e958a4b9,0x2046d8b017,0x269144cf8dd93,0x29419cd91711,0x337027014a57,0x337077f7a139,0x33702c01171f,0x3371466cc31f,0x29419c28c9a9,0x337200a4371f,0x29419c27540b,0x33712e22ebbf,0x33702b1c7a5b,0x337317f7651f,0x33702cb05a5f,0x269144cfb7fbf,0x269144d2b8c51,0x2934d5514ccf,0x137f8b4ccf,0x2941a44f4315,0x2941f12a6125,0x2941a44f4331,0x337d2ac2c685,0x33f7a7fad2ff,0x337d2ac2c6a1,0x2927d5aaffe5,0x292822862123,0x2927d5aaffd9,0xa5bd4f7b205,0xad65234cfcf,0xa5bd4f7b1f9,0x29419c27b457,0x66f39cd0531f,0x29419c5795f5,0x33702b292fdf,0x29419c279c71,0x29419c2818bf,0x29419c2818c9,0x29419ca3bfd1,0x29419d3c26d1,0x337077f7cdc1,0x33702b1dae9f,0x33702bb76ac5,0x33702bb76ddf,0x204661b457,0x33707806db85,0x337077f7a135,0x33702b1c8975,0x33702b91541f,0x33702c8ccadf,0x33702c577079,0x20466218bf,0x3370f169b51f,0x3371e44ddd1f,0x292e495e38e5,0x292e962f3783,0x292e495e38e9,0x14a43a9a8a05,0x151ea7b078cf,0x14a43a9a8a09,0x2941a0e56d15,0x2941a1487cd5,0x3376eba0b795,0x3376eba0b799,0x33769faa2d7f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_8 : LevelNA s13_T 6 s13_d_6_8 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 213 [0xf6a8f8d6a71d80d1b6080d841f71d80d,0xd5080dc92b6a61f6ad9c98940d6f08b6,0xf44480b27f71d80d1b6080d71d80d30,0xdda30d1b17d889f09d889f479f4491f0,0x2c490292cd1f8a79fc9dadac1f6a6a19,0x890492c8989f8980bb92c401e4cdd8b9,0x90b29d85bcdd60e1fa2fb9fc90b8c92c,0xdc2f5ac0d9b39c1d2dd888b2f30d9b3,0x250cc2f9bda30dd971dc2f296a30d398,0x9370cc2fbb2b6ac0dfcd59dc9f71d49d,0xd30d2b69d6a85ddc9d9f8e7f71dc6dd,0xa61da982d82d4971d80d1b6996dd71d8,0x8fc3d85a2c550c92fd2f79c2f0be9295,0x649a42cb9d88a2c82de9fa9a9e9f80b5,0xa2c29c9f649293b88ddf9f291b8bbcdd,0x4b5a252c296]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_9 : List (List Nat) := decSt W_tab 408 [0x3376a035e13f,0x3377ba15d97f,0x337857f6f37f,0x2927d18ff893,0x2927d18fb273,0x2927d2412d13,0x2927d20bd5d3,0xa5595dab465,0xa5595dab469,0xa5549e42a4f,0xa554974674f,0xa56644fd64f,0xa560f4cc84f,0x29419d7e4f93,0x29419c9ec993,0x29419d073f1b,0x29419c24c081,0x29419c9ef963,0x29419c24c082,0x33702ef88cc5,0x33724dbed24f,0x337027013285,0x3370277d55e5,0x337027013289,0x3370e981424f,0x33702702646f,0x337027028c47,0x33718ffc930f,0x33702702cd9f,0x337027020997,0x3370277d55e9,0x3370e9cd75cf,0x3370270356af,0x337027028ddf,0x337027035847,0x33702702cf37,0x3370270359df]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_9 : LevelNA s13_T 6 s13_d_6_9 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 17 [0x68c82c660b809f688772c82d23bc8f09]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (((s13_d_6_0 ++ s13_d_6_1) ++ (s13_d_6_2 ++ (s13_d_6_3 ++ s13_d_6_4))) ++ ((s13_d_6_5 ++ s13_d_6_6) ++ (s13_d_6_7 ++ (s13_d_6_8 ++ s13_d_6_9))))
theorem s13_l_6 : LevelNA s13_T 6 s13_d_6 := (LevelNA_append (LevelNA_append (LevelNA_append s13_l_6_0 s13_l_6_1) (LevelNA_append s13_l_6_2 (LevelNA_append s13_l_6_3 s13_l_6_4))) (LevelNA_append (LevelNA_append s13_l_6_5 s13_l_6_6) (LevelNA_append s13_l_6_7 (LevelNA_append s13_l_6_8 s13_l_6_9))))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 2197 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := decSt W_tab 408 [0x1025b00f1f7b73,0x41c13895ad9fe9,0x2927d1905b63,0x41c090da91db5f,0x33702701db5f,0x102ff86490fb73,0x41c091236c61ea,0x2941a0349cfd,0x41c090da91dcf7,0x33702701dcf7,0x41c090f2d85988,0x2927e9d6d988,0x33706fdc6188,0x29419c27aac9,0x2941a03400cd,0x2927d18fc0cb,0x3370270140c7,0x3f834a2c90ed962,0x41c09404318562,0x41cab8e9a62f62,0x3f834bc7b5f6e39,0x3f834bc7f6bc43d,0x3f834a2b0c7843b,0x3f83eeb06390437,0x41c090da9104e5,0x27d9e94617b87,0x3f834bc7b5ccda3,0x27da4f7dbcda3,0x3f834bc7b5cf3e3,0x29419c24f3e3,0x3f834bc7b6bfb33,0x27d9e8441eb33,0x29419e20bfb3,0x27d9e94617b76,0x27d9e94617d11,0x27d9e94640755,0x27d9e8432af53,0x27da4f7dbbf4f,0x29419c24bffd,0x41c0916c4d1c37,0x3370b8bd1c37,0x41c13895adbf42,0x2927d1c2513b,0x41c090dac3d137,0x33702733d137,0xa41441e7ffbbe2,0xa409f9aabed962,0x41c09188a0c762,0x41c0fe84bc0f62,0xa40a673ca28f62,0x29957bba8f62,0xa40a135d0f6e39,0xa40a13611bc43d,0xa409f99277843b,0xa41441e7e90437,0x41c090da910448,0x41c0914ff41362,0x29419c6e670a,0x41c090daa7e076,0x51fabe4dd37037,0x41c3637078ff62,0x41c36370883b33,0x29436187d373,0x41c14bf0a8cf62,0x41c091a9037762,0x23dbc1fbf50bf62,0x42a2c84a995962,0x41c090f2d8599e,0x41c090f2d87df6,0x41c090da91043f,0x51fae4db4e7437,0x461714feba5962,0x2bfa6786bb33,0x42c1a14aedd962,0x41979d7cdce762,0x23dbc060d02d962,0x2927e9d6d99e,0x2927e9d6fdf6,0x41979cae6a743f,0x2927d18f843f,0x41979cae6a7437,0xa7bfada7437,0x41c5a819e89f62,0x2944cdde0f73,0x41c1995c958f62,0x41c091236c619e,0x41c091236c85f6,0x41c090da910472,0x4197ea1a57343b,0x51fb32473b3437,0x48194f61333f62,0x2d3d0eab6b73,0x43851954a83f62,0x41c13895ad9f9e,0x41c13895adc3f6,0x41c13899bca43d,0x41c090da9104ab,0x5306105f360437,0x29419c24bf68,0x29419c24bfd4,0x29419c24bfec,0x29419c27cdd9,0x2941a03423dd,0x2927d18fe3db,0x41c090da9163d7,0x3370270163d7,0x29419c24e400,0x29419c61ba19,0x2941a06e101d,0x2927d1c9d01b,0x41c090dacb5017,0x3370273b5017,0x29419cc9d9a2,0x41c090ded7aadf,0x33702b47aadf,0x292e497f4143,0x41c0975280c13f,0x33769ef0c13f,0x419775fcbabe0f,0xa55492abe0f,0x41c090da916a4a,0x29419c24bfa2,0x41c090dac12262,0x41c090da910441,0x41c090da910469,0x33702700e6fd,0x51fabe2a4165f7,0x337027016a37,0x51fabe764ecc37,0x51fabe299eb7c9,0x51fabe299eb7b9,0x51fabe299eb7e1,0x41c090da910437,0xa40a135d682ebe,0x41c0916c63d3d6,0x29290942b356,0x51fba6691e4117,0xa40a135d683ea3,0x66f39d293ea3,0xa40a135d6864e3,0x29419c8064e3,0x66ed29e842f3,0xa40a135e1771f3,0x66f39dd871f3,0xa40a135d5666f3,0x29419c6e66f3,0xa40a673cfdfeb3,0x29957c15feb3,0xa40a135d682eb6,0xa4144279a26d4f,0x41c0916c4a6d60,0x41c0916c63d408,0x41c0916c9424e3,0x41c0916c63d3ce,0x29419c803ea6,0x41c0916c63d3ed,0x29419c80306d,0x41c0916c63d3cf,0x3370b8d3d3cf,0x29290942b34e,0x19d37942f6,0x29290942b34f,0x7b37cb34f,0x41c09150fec5f3,0x41c092839d9b4e,0x29419d2f71f6,0x29419c24c02f,0x3371d00d9b4f,0x41c0916c4a6d61,0x51fba6691e3457,0x29419c24c430,0x41c0916c4a7229,0x41c0916c4a7217,0x3370b8ba7217,0x41c0916c4a8b93,0x29419c24bffe,0x51fba6691e3605,0x51fba6694e724f,0x33702700e69e,0x3efca98577b73,0x2785af85b73,0x66ed39537ba0,0x41c090daa7bbf8,0x29419c279149,0x41c090da912747,0x337027012747,0x66ed39537bc0,0x41c090dad06018,0x29419c27c449,0x2927d18fda4b,0x337027015a47,0x46af5e4408bbbdf,0x41c090dbfc195f,0x41c294fb56ff5f,0x46aeda00bc97f5f,0x2b2bf2557f5f,0x46aebb5b59b6971,0x46aeb9beb037f73,0x46af5e44074ff6f,0x41c090da91001f,0x46aebb5b598e723,0x46aebb5b598cda3,0x2c59f4df64da3,0x46aebb5b599a333,0x29419c25a333,0x2c59a1e258373,0x1b168e0373,0x2c598ea7bfb76,0x2c598ea7bfd11,0x2c598da4d2f53,0x2c59f4df63f4f,0x29419c24bfff,0xa41441e7ffbbdf,0x41c090dae4b1df,0x41c0fe84bc0f5f,0xa40a673ca28f5f,0x29957bba8f5f,0xa40a135d0f6971,0xa409f992777f73,0xa41441e7e8ff6f,0x41c090da90ff80,0xa40a135d0ce737,0xa40a135d0ccdb7,0x66f39ccdcdb7,0xa40a135d0cf3f7,0x29419c24f3f7,0xa40a13c64aef87,0xa40a13a1dbe987,0x66ed6df3d987,0x66ed39537bbe,0x66ed39539cf1,0x66ed2924cf33,0x66f39ccddf2f,0x29419c24df40,0x41c090db663c9f,0x41c090dad06016,0x41c090dad07fae,0x51fabe8e98cb6f,0x41c093258b0b5f,0x41c093258b19a3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelNA s13_T 7 s13_d_7_0 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 2322 [0x2695b0660910a0692659111194949030,0x2d09c956655014df3d92d893b3098989,0x69225916219494907014da2d29c9c93a,0x956655072d0b794471444591066214a0,0xd42d0d6925983d00af72de9c9c972a1c,0x5959593d464d792e400d44459eb44847,0x798a774949332e4923d4579454445595,0x44fafa1e4f5d445933d21d798a49079,0x9023d898940db90e89289269843d7944,0x3dc9fb09551a15574d5550b43d21d898,0xc9508944909097418334181b33dc9509,0x61979aa79aa01961184d10a059179790,0x94979aaaa1964906d4a79494982d7979,0x9626aa55d4a79494945d796790eb6925,0xa16d59159111283797910a834116925,0xd110a65d610fb698791194948311126d,0x88b9d089f940b16d990b82d000a9d136,0x4a0ab9d074a30a0aaa198a0a49194988,0x911d9d0aa3d01b93797983415911875d,0x9d9d4ab3d0b936d74aab0978984d2690,0x60910bc3d060b611655d6c9106490090,0x60910bc9d0106dc91066925961949519,0x8789e9d7e929a9c9fb1929a956dc903f,0x1ac9111085df3d92d893b378984db987,0x4d41aa085da2d29c9c93a2da9c91c91a,0x1b9b67b8b2b9ea7b8b209794d3418339,0x7895d0878bf477d8a88877deaea94dea,0xd4a7997d4949791ed1b190e490ad19c9,0x695959370d3db42ed55d5582d45d002e,0x590e70dfb691b1970d1949421970d70d,0x31933ff70c9bf70d70d23ff70c656959,0xd996923ed0233bbf2b9360609119abf0,0xa2a1a33fc9fa2b9492099ba43a23f0a7,0x37970d70d792370d70d470d3370d4a97,0x53f70dcbf143f70d5970dfb694ed370d,0x79434314114ed3b963f233e0d8dbf70d,0x473f79434439447944901c59801c4448,0x943443916d43a444cbf476d4434346ed,0x80c9ed28ed5ab953f27792486d47ed3,0x1b73f31ef3d5a5adb64d40db9f3df3d7,0xd5ed2a8a3f1a2d193d1893f483ff3d5a,0xf291b6ed3a2d29a2da2d29291a1a2da2,0x59591692115911b19494119834a2d83,0xced895504b3f04053c3f41ced110ab3f,0x90969259dedbbf1949219eae9d15423d,0x95202ad41ad002ea7b0e092ad4a1ad06,0xd9794901979490490649692594919490,0xad4790347b3ed449065692594981944d,0x9588eed05901c4900692595194901983,0xa5dd9798b190797949eed7fb31b190e4,0x926980fd794307944fed40b79431e459,0xb0fdab87089ab8989e3f893adab87898,0x6ed0b30d1b3b2a10b44d0ec95665060,0xebf43903aba7d4a9d4193480ba5dc98b,0xb19039b9d8ad99b0e3919997b998b198,0x981fd39430a3d4c0d43432e4c7d9b398,0xfbf00b1fdab870b3d899b89ebf7871e8,0x98b086ddac96ac94ad1ec904fc9c3dc9,0x5d33df21c4996d7308a49334980bc7dc,0xdfb192929e9e9292996da996da986ad7,0xa5ad9d43df3df3db9b9faf3de9294ba5,0xd0ea2d114f1124d3fd47ad5a4b0fd735,0x934d4fd897ad294bf3fc932929b0d72,0xb7dc9785de96b20d14d0af0af090cf09,0x3f5503f05692595fd194951957ade94b,0x981cf0aed74d11924f0550b2b1bfbf09,0xd5c99adc91b0916ad8b061161b0b6160,0x4d6c90b1b2b04f55a3f56d52a5aad5a4,0x854d6550098f7d6bed18a9bad69ad0ba,0xd12d00d00db6d12d300d7219d0d54d05,0xa08d06fd19654dcadc9cad00d8d0d12,0x2cf6aafad4a0aaa8818d0a0a619aa14a,0x7b0a4aaa54f4a0aaa834f0a6aa1b1919,0xbd0a4aaa7fd30a7228d20a19aaaab6d,0xd4a0aafdaa89fd0a0a19aa4a0a064f08,0x69223bd590a194954a0a492bdaa28dbf,0x62b3b2b2b18db4d4a0a4bdaac5d0a0eb,0xd4a4ac6dbb664f8b224ab941d6fd1b9b,0xd69b1b54f6c6d993b3b2b2bdad83cf41,0x38d490aadfd08d733b6bfad7194919cf,0x9b39995bd1939391e9974f4948d0dad0,0xd1929290e6b79ead19a9a984f019858d,0x9a91c92919619a994f66193be929a95b,0x99912da4f30b72192be929a9a958d192,0xd999996bd39d999397fd12d3939d9d99,0x19993939d99b0e393e9912db4f3939d9,0x3297219a9e61c12d8efd3939d9d9998b,0x85cf29e9a9efd2929e9e929a9a9bbcad,0xe291ea92929e9e9a9a92929e9e9a9a9,0x5049aa171c52929e9e9a9a91b6bd19a9,0xb19398896b4391b0997cf0c4d1bdc5d0,0x9afd195692592919494907bd9b39d4f8,0x5a95b4d5291951955e929a9d4f19529a,0xc956b38d194919e9295a97bd19290951,0x993948d39002bc4d896b4396bdc944d,0xd999bd996b6b74f099c4d998bd9b391b,0x80d30d8bd0b30d30dabd30d30d7b5b58,0xa71c71d80d30d2b2b080ddac4f830d1b,0x6661966925961919649bbd054b94f198,0xd66cf5888bb5cfe4fa96091a99bd1911,0x91a9abd6618a968cf0b618a9a966ff,0x5e06621cbd0693e259161219496f4f1e,0x622ddd4ebdbb00222612226dbd224ddd,0xd08d5d8f1de4d0cacaf1dd4dca00005f,0xcbd8a8a11d9cf8a49192d4d8bf4f19fb,0x8905015f92d9b8aab09a11de4d8a8a0b,0x4ba9a9c9c9a8dc9d81cc9562ad5d65a9,0x1cd10cd0110a8db2d15fc98b0b2d2ac9,0x92698e6deb8aab000d0cd78a49197015,0xe1d095a91e53cdf2de6d898901cd7898,0x15d8b25b00e0a30a0a03cde1d2cdc950,0xeea91d1391cb9ea9b67b8b20bea1eb0,0x525f10015d898900f0a8a8591c91d00f,0xa0a6191890a4b0a0acf1962726c98959,0x9259490aaa3bcf60a835f0a0a88891c0,0x1c6eaea8f91c79494945f79796790eb6,0x6ea22b9ea0b9b66091865f6611163b89,0xb9ccf41d75fea222612226acf22b991d,0x5ff98940ef0d993b991c000dcf62291d,0xe0aaa38a49190a885cdf0d20f0890b6,0x91b89098830f0a20f070b10f9a880c3,0x952d1b5cd0b9852d72b35f098989269,0x1b85f06dcf60b611655f61a068966009,0x611c91c8b0669696259619495596091,0xea15d8b25b00a3aaaa30aaa60911b95f,0xf91d6cdeaea91d140fb9ea9b67b8b21b,0x50f0a11d4d0a1ca8910dc5f0896cd8b5,0x7970f791790590a0a7cd0a807d0a0a88,0x1ecf18e5fb913b50f1caca0ca08c8d0e,0xff0d80f0e5f4f0d3b60ffcf05caf0d01,0x5d88a0f0a80f0f5f30a6be4d790a8890,0x5d0115836f52d1b90f0b92b07d1cd0e1,0x78d011597910d1136f11b16f0111d8dd,0xdd902b721df20df0146f11b26f01d5f1,0xa2df199c1c0a1be9c912]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := decSt W_tab 408 [0x29419d950bf3,0x41c0914ff4135f,0x41c0914ff421b7,0x29419c6e6707,0x41c090daa7bc16,0x41c090daa7dbae,0x41c090da90ff8d,0x41977620ef6b73,0x51fabe4dd36b6f,0x49bee51060bf5f,0x2e4594befb73,0x43851954a83f5f,0x438519bde66f87,0x2a5d8d624b87,0x41c13895ad9f96,0x41c13895adbf2e,0x41c13895b04971,0x41c090da90ffe3,0x5306105f35ff6f,0x29419c24c031,0x29419c24c032,0x29419c27c119,0x2927d18fd71b,0x41c090da915717,0x337027015717,0x29419c24df48,0x29419c5a1b59,0x2927d1c2315b,0x41c090dac3b157,0x33702733b157,0x2927d5ce8c23,0x41c090ded00c1f,0x33702b400c1f,0x419775fcb31f4f,0xa5549231f4f,0x41c090da919baf,0x29419c24bfc1,0x41c090dac1225f,0x41c090da90ff89,0x41c090da90ffa1,0x33702700e702,0x51fabe2a901eef,0x337027019b9f,0x33702733b305,0x51fabe764ec76f,0x51fabe29971909,0x51fabe29971921,0x66ed39537bea,0x41c090daeedb42,0x29419c280739,0x2941a0345d3d,0x337027019d37,0x3c715127fa3bbdb,0x41c090dc2ee65b,0x41c093bb53795b,0x3c70ae3f4b36311,0x3c70ae3f8bfb915,0x3c715127f8cf90f,0x41c090da90f9c1,0x3c70ae3f4b0fa43,0x3c70ae3f4b0cda3,0x25ecbf7874da3,0x3c70ae3f4b1c313,0x29419c25c313,0x25ec583ed6b33,0x29419df30733,0x25ec5ed1c5f73,0x25ec5c8ad5973,0x1a1784d973,0x25ec5940cfb76,0x25ec5940cfd11,0x25ec5940f8755,0x25ecbf7873f4f,0x29419c24c001,0xa409f992b6dfdb,0xa41441e7ffbbdb,0x41c090dae4b1db,0xa409f9aabed95b,0x41c09188a0c75b,0xa40aa14d941f5b,0xa40a673ca28f5b,0xa40a135d0f6311,0xa40a13611bb915,0xa41441e7e8f90f,0x41c090da90f920,0xa40a135d0cfa53,0x66ed2924d733,0xa40a135d0ccdb3,0x66f39ccdcdb3,0xa40a135d0cf3f3,0x66ed2933eb43,0xa40a135d3a7643,0xa40a135d79f683,0x66ed9262df83,0x66ed6df3d983,0x66ed39537bc3,0x66ed39539691,0x66ed395620d5,0x66f39ccdd8cf,0x29419c24d8e0,0x41c090db45375b,0x42a2c832afdadb,0x41c090daeedb1b,0x41c090daeef44e,0x51fabebf2ccd0f,0x4197ea1a968fdb,0x2927d1cef94e,0x292eae794515,0x41977661b4c50f,0xa55ae24c50f,0x41c092cc7ba75b,0x41c092cc7bb5a3,0x29419d5d2a73,0x41c0914ff4135b,0x41c0914ff421b3,0x29419c6e6703,0x41977621c4a89b,0x41979cae812bdb,0x51fb324751ebdb,0x42a2c83268bbdb,0x41c090daa7bc1b,0x41c090daa7d54e,0x41c090da90f92d,0x41c09776b56515,0x51fabe4dd3650f,0x29e2e7a74f5b,0x2927e9d6f2ce,0x2927e9d97d11,0x41979cae6a690f,0xa7bfada690f,0x41c53a6bae8f5b,0x2944890c5973,0x41c1995c958f5b,0x41c1995cc34643,0x2942421bf983,0x4197eae8c9a75b,0x42a2c87b2d615b,0x41c091236c619b,0x41c091236c7ace,0x41c091236f0511,0x41c090da90f94a,0x51fb32473b290f,0x2a5d7d337f5b,0x29cf8cac38ce,0x29cf8caec311,0x29cf90bb1915,0x42a2c83251f90f,0x115a77ec1f90f,0x29419c24c065,0x29419c24c015,0x29419c24c033,0x29419c27c911,0x2941a0341f15,0x41c090da915f0f,0x337027015f0f,0x29419c4ff259,0x2941a05c485d,0x41c090dab98857,0x337027298857,0x2941a468a325,0x41c090dec5e31f,0x33702b35e31f,0x41c097526ef97f,0x33769edef97f,0x41c090da9168ab,0x29419c24bfa1,0x41c090dac1225b,0x41c090da90f929,0x41c090da90f919,0x33702700e706,0x51fabe2a3ed08f,0x33702701689f,0x337027298a05,0x51fabe764ec10f,0x51fabe298cf009,0x51fabe298ceff9,0xa40a135f7d973e,0x5200f149cd6117,0xa41441e7ffbbd6,0x375582d14e5bf56,0x41c090dae4b1d6,0xa409f9aabed956,0xa4144230c46156,0x41c09188a0c756,0xa414e9a3059f56,0x41c0fe84bc0f56,0xa40a673ca28f56,0x29957bba8f56,0xa40a135d0f5b19,0xa40a13611bb11d,0xa409f99277711b,0xa41441e7e8f117,0x41c090da90f128,0xa41441e846dad6,0xa41441e8285fd6,0xa41441e83cb1d6,0x76d63a7f41dbf56,0xa4144200305956,0x66d9ea7fd956,0xa4144295f8c756,0x3370d510c756,0xa414af92140f56,0x67477c638f56,0xa41441e7e8f119,0x66f39cd05b19,0x66f3a0dcb11d,0x66d9d238711b,0xa41441e7e8f128,0x33702700f128,0xa40a135d0cfa4e,0xa40a135d0ce72e,0xa40a135d0cf3ee,0xa40a135d1bfb3e,0x66ed2933eb3e,0x66ed6df3d97e,0x66ed39537ba3,0xa40a135d0cd0d9,0x66ed39538e99,0x66ed395618dd,0x66ed2924c0db,0x66f39ccdd0d7,0x29419c24d0e8,0x41c090db4cd616,0x41c090daeedafb,0x41c090daeeec56,0x4197769248c51b,0x51fabebf2cc517,0x41979caea9cfd6,0x51fb32477a8fd6,0x41c090dad05ffb,0x41c090dad07156,0x41c097b77abd1d,0x51fabe8e98bd17,0x41c0914ff41356,0x29419c6e66fe,0x41979cae812bd6,0x41c090daa7cd56,0x41c091030c4d19,0x41c09776b55d1d,0x41977620ef5d1b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelNA s13_T 7 s13_d_7_1 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 2111 [0xf0a0a0eb69223df590a19490aaa5979,0xa0d0f59795d6d490a4988c0f0a4df0ab,0xf079060f5df549049856f0a6df0a5df0,0x6f35f7c0f89b8da91c2b0490991c99b0,0xd1949259eaea15dea66fa9fc1c5507d5,0xea20e0932d87df01b896928b25979d32,0xadf15d32d89df040f5932d7952ea22ea,0x952020e0f9a8df8aea7df009df69028,0x490379498949064969259491959f0f2a,0xf05895a0d550692595194905598bdf79,0x98addf79a398a3393949195fd1ca0ddd,0xd87bdf0e8926980e1c394b303980f393,0x6fdf50d0e1c8989090f9b0e89fd1cd2,0x6ac91b3b2a6ac9c9cdf1c9c95616f650,0xc7979030e79159379fdf6aedfc91a06a,0xb303920f8ad98a8a38a339395b7983e1,0xf898905cd89ab1e893e1c2e89876f394,0x1f1c99e1cc9185fc918e1c0196f50d76,0x92d796f6a86fc91a06ada0b30dc91c90,0x3b0e1c3b3a0f5a5a30fe6d92d92d792d,0x2929a988acd8cd98d2cd8a21f8a11f5a,0x3cd89ccd8911f293bedf1a30e29e915f,0xd20d85de914da8da8d0980f1c0936f09,0x10d194955959559520d1b3bfdf1a8920,0x5ccd10d1b8e1c0d80c5bb5550569259,0x1acd8b0610b8a9a9663f1c0165902f1c,0xbb55f1c51a1a5510d4f1cc951ac91b09,0xc951e11a1a10f1c10d2b9e1c55bb52a5,0xc64f1c1a16f1c6c91f1c1bcd8b011c91,0x9a31f38a49193009509831f009ca07f1,0xdb941f440ecd34445951f21d41f8aab0,0xe4a724a4a0edd851fc9502a15a91e5f8,0x2a5b00b9b9f1d49a9a5bab02f1d11020,0x19124aa4a00dd19691d34962ac969695,0x94aaa7502c64a402c4a61f4a8888b6f6,0x6941f6f4a794949e6f796790eb692594,0x1112807f591591ddd143e2379b6f121,0x18a02c1641001fb69221ff1c11949411,0x263bc6f681d9b6621837f1269ea179d1,0x2b991d6ea22b9ea1b9b6621881f22616,0x7d62291db91dd4a09dea226122260dd2,0x81f42d37f42d4a02c407f993bd6f0001,0x7d17faa78a49194a8b1f42d847f0890b,0x18812c4a2b47f070b91f4a71f4a327f8,0x27d1ba1f0191d1b91b937961f1441eb4,0x1bb1f0617d60b6116f6f67a066246011,0x60b61402c8b06696259619495696091,0x42f1d1124aaaaa74aaa2aa60911b612c,0x4a71e84a4aca69d1d0b0b94b62f1d110,0xf094a4a77fd4d4ad1f09ca8819d4a4a8,0x1f4a0eca1ef1d4acaa7f4a2dd4a888e1,0x9caca0ca083ddf1dca39dbb09091ecae,0x9ca29dbb09bb0e09849dcacad1fbb090,0xeca87fcad22c05ca0c22c0e098b7fbb0,0x70b1b39d31fe4d4a4a8e7fca8d7f0890,0xfa0b4b7b19decdf1df1d85dd4a2bd7f0,0x9099bc1fd5d00e095869d27d1bf22c0,0x12c0978d009696909d1d0e090b1be7f0,0x49291d28732c009090b1bf7f0091b6bc,0xbd912d712d69ba218f32a292bf939023,0x330eb986ddd9d9ba69f9f912dfbd999f,0x9712df1f11db96ddb969b919ddbcb3b9,0xa691be9e92a3be9a93be9e938f2ac1fa,0x94aaa694a7dd19e32c24af1fe9e928f2,0x4a88242c0eb6922142c59042c4a4a194,0x902f3b5d6d494a842c492742c4a8542c,0x77f8be32c7dd12f4a8d42c4a88a42c06,0x342c78052c3742e1fa42cb6f333242c2,0x6f9948f00287f68f5490497d1f8dd0dd,0x2dd78f61f358f497f202ca9690490f9d,0x52c42352c69252c422a12fa9742c55b9,0xf907f43a4443a3a44392e86948552c44,0xd11d7952c9a7739dd4f922f8694f94f9,0xab9a39dab9a452c17f9a3311d11d3311,0xdd12a118c52c4b52c232fab9a22f9a69,0xdb2d1a1ab2db2d292a888e52c1b2d2a3,0x2d2a0b9dd2a69e92a2ab2d2a88f1a1b2,0xc10fb6922141591052c194941692f1db,0xf1d152c18f5f1d462c5421290c118262,0x11a62c290c962cf1d88662c0f1d69a8f,0x62c4bf9262c0402762c052662c11462c,0x2698b62c0eea22aa62c158690509a3b3,0x7fea09df9ea7b0909ea69ba888d62cea,0x71f9a1dd0e9a7372cf9852fba69f9f93,0x91d1eb9d8f9a1b52f9a699a49d9ad62c,0x98b2672cb90b62fb969b959db9b8f1b9,0xa2a09072c17d3b2a2a69fb3b2a60b666,0x92406496925949eb697a80b372c2a692,0x22c006559221949fb69772c879490724,0x255069259519490569f8f24e8f042e2c,0xa72cd98a3e8f7d9d94919528a72c0524,0x91e45919fd9c72cbb709a9ad7fd9d98a,0x72fb9c72c440b9b9f22cb94409fb9437,0x1f8fc9772c09c9dac9562ae7f6589006,0x8a78a70ed982a819fc97a00e2a6b2ac9,0x96e429fd9f72cbb7052f22f47f8a398a,0x9282c00982fc0df72c44062f6dda1f43,0x1b091b09c9da382c1b09372cb1f1b098,0x311d11d3da829fc97a09dd28f6a0b30d,0xd1bc72c47add08f31d31d57f41f11d79,0x988fbd8f5dd812c51f78a582c8a39f31,0x4e92b1b19f7a732fe9e92915fe9e93be,0xdb2d1b0d8a82c1672c69d1f8dfa4982c,0x695b0d1b1b72f7a4f1fb0db0d2972db2,0xb52c5550569259c82c19495696952a69,0x2c00b669d82c0695d1d2b1b282c0513f,0xc91b09149f8b061618a9a96642f2b7e8,0xa5292c5192c57a8b52a58f82cc957acb,0xc950e097afb09d1d1b2b382c55e52c52,0xc6fb091b59f8b00998f38f1b0909f82c,0x54daaaa05162c097ae9492c669f7a392,0xb05bdd5110cdd144bdd1105aaaa0092f,0xea8892f67b098b2b9ea1beb058b25b05,0xf4888b2f0898b92c5089879f88879f0e,0xc3e42bd9f6a2c48d2f1e4d9f4c9f44c2,0xca2ceaea2b4bb2feaba2c48f9f4448a2,0xc444882b2c8aab01b3bd2f1b2c8a8888,0xb3b2c89890ba2c0e8981b2b2c440da2,0x6a2cc98cb2c58ab2cc98bfa2c89580b,0x2c2e1fb2c11db6eb2cca080b4b2cc98b,0xc2c050ca5c2c6609183c2c1091e1880c,0x1b1c2c31f0cdbc2c5888c2c01b0c2c86,0xd0e09112b1b9c2c01ecd118882b8c2c0,0x91ec2c506155055509091b1bac2c01c,0x983d2c060912bbc2c0109106681d2c66,0xd2ce953b4d90723443722950b8939034,0x7d2c333458888d2c57d2c06d2c554905,0x7789ad2c3348d2c194949991b00390c4,0xbd2c]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := decSt W_tab 408 [0x3751a7b143cbf7b,0x3751a7b143cd0d6,0x37524a99f18f117,0x41c25476bc5f56,0x41c25476cb9b33,0x2942b781b773,0x41c14bf0a8cf56,0x41c14bf0b80b3e,0x29421187f17e,0x41c111dfc67cd6,0x2941ed18ed16,0x23dbc1fbf50bf56,0x42a2c84a995956,0x41c090f2d8597b,0x41c090f2d86ad6,0x41c090f2daf519,0x41c090da90f11f,0x51fae4db4e6117,0x446736fa1b5956,0x2aeb6dca1b33,0x42c1a14aedd956,0x29e2e7b68b3e,0x41979caf264616,0x29a8d6c4fcd6,0x41979d7cdce756,0x23dbc060d02d956,0x2927e9d6d97b,0x2927e9d6ead6,0x2927e9d97519,0x41979cae6a611f,0x2927d18f711f,0x41979cae6a6117,0xa7bfada6117,0x41c1995c958f56,0x2942421bf97e,0x41c091236c72d6,0x41c091236efd19,0x4197ea1a57211b,0x53a04da9b7e156,0x3478a9058f56,0x3478a933463e,0x33706fdc617b,0x33706fdc72d6,0x33706fdefd19,0x33702700f152,0xac966c7211b,0x43851954a83f56,0x2a5d8d624b7e,0x41c13895adb0d6,0x41c13895b03b19,0x41c13899bc911d,0x29419c24c016,0x29419c24bfa5,0x29419c24bf61,0x41c090da912c11,0x29419c279611,0x2941a033ec15,0x2927d18fac13,0x337027012c0f,0x41c090daacd519,0x29419c433f19,0x2941a04f951d,0x2927d1ab551b,0x41c090daacd517,0x3370271cd517,0x41c090dbc94c56,0x29419c258353,0x41c090db336f96,0x3d76e2c2194bf56,0x51fabe29803fdf,0x41c092d08a9919,0x29419d5fb651,0x41c091e1b2c719,0x3d76e2c21975b19,0x2941a45befe5,0x2927d5b7afe3,0x41c090deb92fdf,0x33702b292fdf,0x292e4960c643,0x41c0975262463f,0x33769ed2463f,0x419775fc9c430f,0xa55490c430f,0x29419c24dd93,0x41c090da90f131,0x41c090da90f121,0x41c090da90f149,0x33702731224f,0x337027312256,0x3370271cd6c5,0x51fabe29803cc9,0x51fabe29803cb9,0x33702700f121,0x51fabe29803ce1,0xa40a135d0d353b,0xa40a135d0d3073,0xa40a135d0d91ab,0x29419c2591ab,0x41c0fe84bc4a43,0xa40a673ca2ca43,0x29957bbaca43,0xa40a135d0cfa46,0xa409f992d55ad3,0xa41441e846dacf,0x41c090daeedae0,0xa40a135d0d452b,0xa40a135d0eb08b,0xa409f9aabf0123,0x41c09188a0ef23,0xa40a673ca2b723,0xa40a135d0ce726,0xa40a13615b1fd5,0xa41441e8285fcf,0x41c090dad05fe0,0x22b829ecbeb63,0xa409f9aabee7a3,0xa4144230c46fa3,0x41c09188a0d5a3,0xa414e9a305ada3,0x41c0fe84bc1da3,0xa40a673ca29da3,0x29957bba9da3,0xa40a135d0ccda6,0xa40a135d0cbf6d,0xa40a135d2625d1,0xa40a1361327bd5,0xa409f9928e3bd3,0xa41441e7ffbbcf,0x41c090daa7bbe0,0xa41441e7ffbc08,0xa414425d4c21a3,0xa41441e8002cf3,0xa41441e80041ab,0xa41441e83cc023,0x4a9075048eb63,0xa41442003067a3,0x66d9ea7fe7a3,0xa4144295f8d5a3,0x3370d510d5a3,0xa414af92141da3,0x67477c639da3,0xa41441e7ffbbce,0x66f39ccdcda6,0xa41441e7ffbbed,0x66f39ccdbf6d,0x66f39ce725d1,0x66f3a0f37bd5,0x66d9d24f3bd3,0xa41441e7ffbbe0,0x33702717bbe0,0x66ed39537c49,0x22b5be8d5b1a3,0x22b5c1d75d973,0x27d9e94617b73,0x3755826b16b7b76,0xa40a135d0ccda3,0x66f39ccdcda3,0x4a8e09a52b1a3,0xa409f9aabf0de3,0x41c09188a0fbe3,0x41c0fe84bc43e3,0xa40a673ca2c3e3,0x29957bbac3e3,0xa40a135d0cf3e6,0xa40a135d0cbfc8,0xa40a135d631bd1,0xa40a13616f71d5,0xa409f992cb31d3,0xa41441e83cb1cf,0x41c090dae4b1e0,0x41c0914ff447e3,0xa40a135d0cf3e3,0x41c090f2d88de3,0x2927e9d70de3,0x41c091236c95e3,0x41c13895add3e3,0x41c090dae4b1ce,0x29419c24f3e6,0x29419c24bfc8,0x29419c7b1bd1,0x2941a08771d5,0x2927d1e331d3,0x41c090dae4b1cf,0x33702754b1cf,0x4a8e0cef2d973,0x66f0e0751573,0x76d63a190a37b76,0xa40a13d26ff173,0xa40a13ae00f503,0x66ed398646db,0xa40a135d8e4873,0x23df9d1c008fb33,0x16824475f5b73,0xa40a135d9afbb3,0x635c79a9e97fb33,0x3e58242e5fb73,0xa40aa14da35b33,0xa40a673cb1cb33,0xa40a135d1bfb36,0xa40a135d1bfcd1,0xa40a135d0cbf57,0xa414420030594f,0x41c090f2d85960,0xa409f9aabed978,0x66ed2933eb60,0xa40ab4a89e8b33,0xa409f9aabf4f3b,0x66ed7a18e503,0xa409f9ab406273,0x16824373fcb33,0xa409f9ab4d15b3,0x66ed29b2ebb3,0x19d343ebb3,0x3e58232c66b33,0xa409f9aabed94e,0x66ed2933eb36,0x66ed2933ecd1,0xa409f9aabed957,0x66ed2924af57,0x66d9ea7fd94f,0x2927e9d6d960,0x41c0fe84e9c633,0x29957be84633,0xa40a135d3a7636,0xa40a135d3a77d1,0xa409f9db52e153,0x41c0fe85294673,0x29957c27c673,0xa40a135d79f676,0xa40a135d79f811,0xa409fa40874753,0x41c09188a199ab,0x41c091892f03b3,0x2928802d83b3,0x41c138961ad673,0x41c09188a0c74e,0x29419c91f676,0x29419c91f811,0x29419c24bfef,0x29287f9f4753]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelNA s13_T 7 s13_d_7_2 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 2336 [0x194903da9f420695959dd2c463d4cd2c,0x2c03d88ed2c256959590e03dfb69690c,0x84e2c60e63d263d3e2c2242e2c690c1e,0xd00d3e2c723dd2c27e2c790c6e2c63d,0x2cd0d00d00deb2cb9f7721d219d0d330,0x244be2c692b9ed2c46ae2c8d0d00d88e,0xa2b9e2cba43afd2c002b4e2c692ce2c0,0x2c5fe2cfa2b9ee2c0205e2c79a30e2c8,0x2403d440f2c63d03d41b7e2c7a2a1a2e,0x3d5903dfb693f2c37903d81f2cd3dc2f,0x63d2463de0d87f2c03d884f2c21b03d0,0xff2c28df2c63d88af2c11e63d9f2c63d,0xf00d9f2c300d3300d00d880f2c2003c3,0xce5d2403c00d00d88103c0e00dfb2cc9,0xd459603c44423794441100d503cb93f2,0x4e4903c48703c2e4103c0c2c44af2ca0,0xc793c03c481af2e4203c3a4444f2c439,0x2cd2f00dbf2c3300d00d5f2c9a00dd03,0x9013c424f03c00d2b1b703c400d00d1c,0xa64d89990c8213c2cb5bcf2cb96f2c28,0x3c40ef2d2c2c5a2cf2d40db9f2df2d5,0x12af10de1d11513c410d413cf2d1b1b8,0xc1a1e1de1d8f2c2a2993d813ce1d82af,0x5913ce1d3b1b1b903c4e1d403ce1def2,0xc338a3a3a0405b13c11a13c505151550,0x13c44d13c1e4c13c1b13c40d40d89a13,0x955957945223c115123c511558f13c4e,0x523c454443a3a3e4423c45323c454545,0xb323c500d1be13c300d3300d79723c48,0x1d0b623c55e1d155e1d2e5923c00d1b0,0xb023cb9f2d40d40df2d23da90ca23ce,0xb23c5009be2c250eaeaf2d80b1b423c5,0x190c23cfafa4b23c778ababa00509098,0x8d23c79490497979490019496925949,0x3c045603cce2c445c2c0595692194959,0xd3af05a0d5506925951949058033c4f2,0xf8a79a3f23c8a8a49191949019562da0,0xe45988333c8ad0d0323c703c8c2c8a3a,0xe8926981b333c4409c2c4a0d44b93792,0x89890423cac2c8962d8989033c7d23c0,0x3c52a5133c5e23c65933c550b0b433c,0x92e8ab33c99998aa33c080b533cc9509,0xd4396e488c33c8ad0d0523c1afd98a3,0x3c89890723c9b89ab5e8981bc33c440c,0xb30d3b6c9443cc95af3b664af60b0bd3,0xb2c491904980be33cc950c03cdac96a0,0x21d79490a33c79794919569259790490,0x1d3791b2c191ed0da933d543c549543c,0xd319643c21d7949b33c49791b19d0d72,0xb7b333c4d0dcc2c2b2c31d41f7930e00,0xd923cdc2c3b2c5ae6d21d721d21d789,0xbc43c88b43cec2c8a80b8b7b433c89d,0x8b7b533c5d0df03ce951f292cd643ca9,0x8940d2c5b2c5a43df2df2db9b9faf2d8,0xd1053c1053c10de1d1410d6b6b7b633c,0x9d1d5b6b7b733c54b0df8d2924de1de1,0xcde934deddedd098153c09153cd1d098,0x56925910d1949554b6b7b833c58920d3,0x513cd0d10d353c5d1d10d6af04afbb50,0xdb43c55af5bb52a5bb5a4d7afc95ab5,0x565561a5682bc43c0c952af553c5d1d1,0xd713c6753c10d7af653c091d43c50615,0x8b9b933c4813cfe2ce1d174d88853c10,0x949036920a38b53c2626cad1d253ce1d,0xb9b6c53c8b2328e53c794949d53c797,0x163c91d41d41d063c91db9cb6b53c8b2,0xa7349263c6f53c09e53c7063c39d53c8,0x919df9d9862681d2172327211ca2ca2c,0x63c1e6166091c12c2b722a62ac1fb917,0x3c119183663c1830a563c31116609183,0x6fd2bd9b664a198b20970909d1f0a356,0x8863cc6f8563c6ab0918b2b9b53c763c,0x3c496963ca9463c4b863c99363c58888,0x8d4a0a67490bd63c6657097b63c31a6,0xe1fd4d660918173c666109177f073caa,0xc90c10e0a573c0a0a473c0a44aaa373c,0xc110aa73c0a973c0a8773c0a0a673c83,0xa8d73c0ac73cc90c10a1192e0a43b673,0x9129d50f18d7b0929d4a083c0af73c0,0x8883c0dad05783c0888884b3b673c6ab,0x193c68888c83caa2b4b4b173c99fb588,0x4b273ca9f30c97fb8dead8393c6293c0,0xa0a4a0a5b61916aa88887bc83caa2b4b,0xd0a40a0a10aa93c4a0a6bd83caa383c0,0xd4a890e4a8b93c0a6be83caa483c832d,0xe93c50bb93c4a6bf83caa083c0974a07,0xffadc982a3c19680a3c5f93c683c6cb6,0x76111900080b0b6b093caaa73c1a7fd5,0xcb6ea92f6609184a3c61196166091aa0,0x591119494901900660914a6a3c626116,0xd1961b00b4a3c363c7a3c66091aa0692,0x4a0aaa88a3c763c0a0a61914a0aaa00d,0x7979da3c110a1660918ba3c66119aa3c,0xcf2bd9b6763c098b28b2da3c110a1149,0xc888888da3c609160dd8b2b9c53c7cd2,0x1b3c10a0b3caa4961bca3c1901b1b8a3,0xa4b3caa49aa3c4a49193b3c660094a4a,0x3c879790a0a34aaa692596b3c25b3c6a,0x9798b3c791d90c79790a83595979797b,0x4fc5d0491949090978383ab3c799b3c7,0x3c4a3c240c09989f94d53c8bb3c0c4d3,0x944f0eb69259790e49198888db3c498b,0xaa192e4982c3c7949db3c49795a3c797,0x794c3c4a7949eb3c4979aa1974934979,0x5c3c7979fb3c49183fa790a0a30e0b59,0xc3c4909ab097b9e53cc8d4a4a74a2698,0x8d54fb4d3b656665491900b5c3c4a0b0,0x4ab2f80b80b1c3c49ab3c13b2a1f53cd,0x231119aaaa699f091660914a8c3c6116,0x188c3cba3c173c7a3c66091aa9c3c726,0xcb9f4a4b0a7238af2bc3ccaca262ac3c,0xc4a4b0aec3c72dc3c2190eaa30a0aeb2,0x111d3c60091222bc3ccaca2aaca08fc3,0xafcaca12b90aaca06609182d3c020662,0x84d3c6959659fb5b1194960916959598,0xab9162661dc3c81dcab9126cadb66091,0xe4d7d3cbaf93a4d3cf92bec3cca6d3cc,0xa2b9ca2888d3cca79a35d3c9a3d3c39d,0x209dd3c212a0b62afc3c3ddd5d8bd3cf,0xf1d2eca42f1d10abd3c60d3c4dd78d69,0x128fd3cf1dcaed3ccaf1df1d1eca473c,0xe3cfb2cc9f0e0aca32121ca121e3ce0d,0xa0a85e3c30a0a30a30e0a4e3c23e3c22,0xe129e3c12e3c1411ca820acaca87e3c0,0x11cab91113e3c0acaf1d11188ae3c222,0x88ee3c91d1b91e1da3c673c1de3c1d9f,0xdb991d2221bdd91db991d2241d94d111,0xd8223f3c41d81f3c91db912221563c91,0x5f3c591fb5b837914e3c111ca4f3c191,0xcf0d9f3cca41f3c4f0da0d48f3c11188,0xe3c398b3c773cf0d5e3cbf3ca0d48af3,0xff0d89af13af0d4f0df0d1b2bee3cf9a,0x9abe3c1c2cd2f0a0aed3c7930a0a88aa,0x4cca8caf0a3b9af830a30a0a1b2bfe3c,0xcca704cb97f3c24b6e3cca28504c0940,0x2d2c2c5a2c52d52d2888904c0927d804,0x2bdf3c140d52db952d52d5a9b3c973c5,0xb3c17e3c11fd3c411f04c1148d04c52d,0x237910d1119b2baaf11a1e14f3c12a1a,0x18e3c16a2c110e3c4159214c118014c1,0xb53ccdd1ea1212115b2b2bbaf111a73c,0xc0cd314c51514c118314c6b9112663c1,0x1b73c11c53ce9f11ea112121cd51d414,0xf0dee3c914c51814c118614c61161122,0xa14c110915d79d09714c0afe3c0a614c,0x4c1e1c73c11a14cb14c8a2c1191d110a,0xd1f3c4f0df0d04f14c595121211188c1,0x92f3cf9c14cd73cf0d99d53c4024c0a0,0xa0a49198324cf0d8124c1f0df0d03a8,0xa2b124c10e0a373f3c9ad14cf9f0a0a3,0x3c1aa2c10fb695b126119495598624c0,0x2d8979d26979d5b1824c11b224c111f7,0x324c1090951d083c52d7e53cba2c52d5,0x924c52d0b1b]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := decSt W_tab 408 [0x3370d510c74f,0xa40a13c64aef76,0xa40a13c64af111,0xa40a13c64d7b55,0xa40a13a1dbe976,0xa40a13a1dbeb11,0xa40a13a1de7555,0x41c0fe84bc0f4e,0x2941e0f3e976,0x2941e0f3eb11,0x2941e0f67555,0x33ddd12c0f4f,0xa40a673ca4808b,0xa40a673d30cbb3,0xa40a673ca28f4e,0x66ed6df3d976,0xa40a673ca28f51,0x66ed6df3db11,0x66ed6df66555,0x66ed2924af89,0x67477c638f4f,0x29957bba8f60,0x2a5dc202a973,0x66ed6df3d973,0x307d8b7cd973,0x29957bba8f4e,0x1a1784d976,0x29957bba8f51,0x1a1784db11,0x1a17876555,0x19d2b5af89,0x29957bba8f4f,0x7425f48f4f,0xa40a135d0cbf68,0xa40a135d0cbf58,0xa40a135d0cbf71,0xa40a135d0cbf61,0xa40a135d0f4e59,0xa40a13611ba45d,0xa409f99277645b,0xa41441e7e8e457,0x41c090da90e468,0xa40a135d0cc430,0xa40a135d0cc420,0x66ed39537b80,0xa40a135d0cc439,0x66ed39537b99,0xa40a135d0cc429,0x66ed39537b89,0x29419c24c429,0xa40a135d0cc419,0x66ed395381d9,0x66ed39560c1d,0x66ed2924b41b,0xa40a135d0cc417,0x66f39ccdc417,0xa40a135d0cc428,0x29419c24c428,0xa40a135d0d254b,0x6856864efb73,0x610c448d6fb73,0xa41441e7e8e91f,0x41c090da90e930,0xa40a135db1d991,0xa649dfaa667d11,0x6856864efd11,0x9aaf67fb3cf7d11,0x610c448d6fd11,0x66ed39589b25,0x66ed29274323,0xa40a135d0f531f,0x66f39cd0531f,0xa40a135d0f5330,0x29419c275330,0x66ed2d339f83,0x66f3a0dcaf7f,0x2941a033af90,0x66d9d2386c4f,0x2927d18f6c60,0xa40a135d0cdd93,0x66ed39537b86,0xa41441e819224f,0x66f39ccddd97,0x66f39ccdbf69,0xa4144350303b4f,0x33702700e605,0x33702700e600,0x41c090dac12260,0x29419c24dda8,0x29419c24c036,0x41c09739f9b760,0x29419c24bfb1,0x2caf0df53f60,0x15dbb9f71bf60,0x29419d623ef3,0x85096f9aafb73,0x41c090db4cd60e,0x29419c25353e,0x41c090db4cd60f,0x337027bcd60f,0x41c092dcad7073,0x29419d675373,0x41c090db45374e,0x29419c253076,0x29419c24c037,0x2927d243b753,0x337027b5374f,0x43851954a87a43,0x41c13895adda46,0x41c090daeedb43,0x5306105f93dacf,0x41c090da90e4c5,0x29419c24bfbd,0x41c090daeedaf1,0x41c090daeedae1,0x22d58d7926cfa43,0x4197769248b85b,0x51fabebf2cb857,0x29419c24c485,0x41c090daeedfb9,0x41c090daeedfa9,0x22d58d7926cfa46,0x2927d1ed5f9b,0x41c090daeedf97,0x3370275edf97,0x4197769248c04f,0xa55deb8c04f,0x41c090daeedae5,0x41c090daeef913,0x29419c24c019,0x41c090daeedb01,0x51fabebf2cba05,0x51fabebf5cf64f,0x33702700e6b9,0x51fabebf2cba21,0x29419dc2c473,0x41c090db663c8e,0x29419c25452e,0x2941a108fc95,0x337027d63c8f,0x41979caea9cfce,0x2927e9d70126,0x41979caea9cfcf,0xa7bfb19cfcf,0x41c1995c95b723,0x41c091236c8926,0x41c090dad0600a,0x51fb32477a8fcf,0x41c090da90e50b,0x41c090dad05fd8,0x41c090dad05fe1,0x22d58d7926ce723,0x41c097b77ab05d,0x51fabe8e98b057,0x29419c24c4cb,0x41c090dad064a0,0x41c090dad064a9,0x22d58d7926ce726,0x2941a073249d,0x41c090dad06497,0x337027406497,0x41c097b77abb7f,0x337703eabb7f,0x41c090dad05fe5,0x41c090dad07e13,0x41c090dad05fd9,0x51fabe8e98b205,0x51fabe8ec8ee4f,0x33702700e710,0x51fabe8e98b1f9,0x41c0914ff41388,0x29419c6e6730,0x41c090daa81d06,0x41977620efaccb,0x41c0914ff48473,0x41c0914ff4992b,0x3751a7b148676e3,0x41c092f90367a3,0x419831c4b70ba3,0x41c0918cad2ba3,0x292883ababa3,0x41979d23cd91a3,0x51fb32bc9e51a3,0x41c0914ff421a6,0x41c0914ff4136d,0x41c091500d79d1,0x41c090daa7bc1a,0x41c15268779bd5,0x41983112b19bd3,0x51fb793f959bcf,0x41c0914ff421a3,0x41c09151486f33,0x29419d791b33,0x41c0915063d4b3,0x2928476254b3,0x19d32570b3,0x41c090f32200f3,0x2927ea2080f3,0x41c09123b608f3,0x41c13895f746f3,0x41c0914ff4134e,0x29419c6e66f6,0x29419c6e6891,0x41c0914ff4139a,0x29419c24bf9a,0x29421596d355,0x292846f29353,0x41c0914ff4134f,0x33709c64134f,0x41c092dcad0da3,0x41c090daa82cf6,0x41977621a3a353,0x41c0936e6925a3,0x41c090daa841ae,0x3751a7b145625ce,0x22b5be8d58b66,0x22b5be8d57d2d,0x22b624c6925cf,0x41c14bf0a8dda3,0x41c2e8daecdda3,0x41c2e8dafc0b33,0x2943149d7173,0x23dbc1fbf50cda3,0x42a2c84a9967a3,0x41c090f2d867a6,0x41c090f2d8596d,0x41c090daa7bbd7,0x51fae4db652bcf,0x41979cae812bf8,0x42c1a14aede7a3,0x4553b6a74de7a3,0x2b7fd1fa8b33,0x41979d7cdcf5a3,0x23dbc060d02e7a3,0x41979cae812bce,0x2927e9d6e7a6,0x2927e9d6d96d,0x41979cae812bd7,0x2927d1a63bd7,0x41979cae812bcf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelNA s13_T 7 s13_d_7_3 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 2546 [0x11b424c1114f3c2a111f53c111a65614,0x4a42d4b5b959decd9a49d31ff95924c1,0x4b0f942dea42d08b26921c7ff1d4ab7f,0xa24c242d4b0ba42df94f942d1b99f98b,0x6b9a39a6b9a4a74a4a4919c24c42df98,0x27d40e2b59e24c6b9a1ba24c26b9a4a7,0x4cb9b90bb24c21b91b927db937927db9,0x4c212a12a3b2a3b2a3b2a09fb0b656f2,0x234cea134c6b916034c0ebb090980bc2,0xee3c8c3cea3c183c334c434cea334cca,0x4c4a0b3c383c6cb68888534c6c2d614c,0x1d714cfe3c4c2cca2cb7ff5fb34c4aa3,0x1b3c483c1da2cc7f1b9118885b534c64,0xc583c09ea2cecf691e09112b4b634c61,0x3c0912e609091b4b734c6b9814c092b3,0x90b6b96cb6144c660914b834c661163b,0x2240f60914b934c61683c6fa2c091666,0x91098b288444c67bb9344c209244c8b,0xb90981d660918744c61165b3c763c67b,0xaa44c098b241d4a944c67bb941d28b22,0xcea444cea8eac6d9b6134c8b2b9b44c4,0xa434c8bf9ea154cea8888c44c1f3c744,0xcc2d2f3cf96a3c863c944cf9c2d063ce,0x554cf9454cc2d8254c2ea81ff9c2d314,0xc6b9a841d4a77d6ab8b2b94a854c4a88,0x841d4ab54c4a8954c41d254c41d4aa63,0xc9a844c79f544c9a41d6cdd54c4ac54c,0x4c41d5bc44c24a91f9a41d414c41d3f3,0xbf1b991db9b991db991db988f54c9ae5,0x4c2b91b91b63c41db9189f644cb941d8,0x222464c2e2364c1264cb9e54c41d5bd4,0x514c09c63cb9163c09a2fb9b5f3cf66d,0x6144c6564c09264cb94b2b5be44c22b9,0x918b654c60b6116d63c6b92c8b2b96cb,0x3c3b2a1c5fcfd95d0b616764c6664c60,0x9364c15b1b6bf44c2614f3c2a3b2a126,0x14c8f3c05956a44c49783c19496564c0,0x4a0d4c44c8a3af8a134c0206926b44cf,0x864c3b6894aff44c5008962d8989d44c,0xc024c9f3c04a0d4054cbb3c883c99c4d,0x914caf3c6d3cf0dcb3c983c4545ca154,0x95cb4b089f98988a64cf0d964c1234c4,0x34c08f64cca8d64c0989cacaa83c8958,0x4a0d99c4dfaf588174c5334cbf3c5554,0x980bf62da0d574c04afa0db83c0089f9,0x64ca74c99974c254c99eb3cd83c874c9,0x4c9ba24c39124c9af174c574c8a2b2b9,0xd42be64cf0d4f0df0d888b74caa0d935,0x4c10c0d454c9bb24c39fb3ce83cdafa0,0x62d897ba64c42dba42d8942dca882bb7,0x81b1bc74c5b050d324cd90c3cf83ceaf,0x30d1c3c55b2bb64c0c9484c05654c500,0xb0b1bd74c60da754cabc24c6a424caaf,0xa89884cf94784c99684c934cfaf042d1,0xb0b1be74c60baf093cc92b2bc64c0c9b,0x96111966aa60091854c49993c49192b0,0x9a84c4979790e497966091aa774c1901,0xc8a9b84c9a3c4969b7949874c6924925,0x919c84c19a93c6719494919a54ca94c3,0x84c8a4a0aaa194919d54cd84c19b54c4,0xaa2bb84c4a0a974c619aa19a34c0a0ae,0x94c494a3294c490e79aa194cb34c094c,0x8f7930a0a30a0a49494c4a79a74c4973,0x94cb74c1aa31de54cdbd24ccc2c2b2c0,0x24cdc2c3b2ca0f4a74a4a74a74a4a885,0x93c064cec2c8a881b594cc74c09aa5a6,0xc29724ccaf5dd8cd494ca98a8b94c8a5,0x4aa94c3b0b694cd74c6aae9164cebe24,0x4c770a4c9a3f94c6afe94c4919f34c8a,0x4c6aa304cfc2c4b2c432c9cdf84c8a1a,0x52db952db9fa27dfa6b52d2b0b794ce7,0x8bb594cf74c0915a5c3cb93c0d2c5b2c,0x84c611364c1f24c16c3c69d1e141114,0x632c1141fafa1b937910d11591ab694c,0x9890e092b1ab794c184c61c93c16b2c,0x894c284c60909924c097c3c36f09fb1e,0x6f0909897bb909709d1d8b220969098b,0x144c05098b994c384c609d93c097b2c4,0x656664c3b665091a94c5615590505091,0x66116609160606091b94c55611a65091,0x950b618a9a966764c4a4c660915b484c,0x66fb0b6618a9656091c94c8b0610916c,0x666c9bb2cc9d1d091d94c584c6610916,0x49bbd496091e94cfaf51f93c6bb2c091,0x7949684c497949796496969492595949,0xcb2c6669696219196ab10d6aa3c7669b,0x1676d1d66091f94c784c6214c0912a3c,0x910a4c884c65a4c0913a3c6db2c09166,0x911a4c8b017a4c66a4c61b091663b660,0x8a4c2656b33259719494d2c2270d4960,0xb3259712194949606aa4c270d9a4c70d,0xa4cf9d90f9f98a4c0702662190dba4c6,0x2aaa4cc9566552ca4c9b3939f930e39b,0x5832c0a49da4c49e929292aca4c30e29,0xa0b4c0afa4c0a036922ea4c590a1949,0x39394b4c3398894b02bfa4c004981b4c,0xc79494b4c37979349698791e49085b4c,0x3bf5a5a0b5b4c35a1b4c892bf26957b4,0xf991d3493bf292951bf3810952b4c535,0x9b4c79494b3796496923493909534939,0xdc9c9ab4cdb89899b4c4934959349328,0x2f89f98cb4c39394939396be2f89f980,0x1d5b4c89cb4cd9ab89fb4c0eb4c3a39e,0xdf2f80d1bf3980c4c50dd9eb73ad9d9c,0x4c1b80d80d1a3a0e6adaca4cc9db4c80,0xe9fb61d14de9e90961d09093bf5a090c,0x24c4c03c4c349193020dfb61d0c4c1a7,0xc55c4ca92963269b79491c4c37934969,0x21df4929609129f2f49610b67c4c66c4,0x28ac4c4a9c4c20769222598c4c194952,0x4bfd9f97f94f9d90f9f99c4c0702cc4c,0x56bf0b79794bf7b9bc4c4790b595bfd9,0xd4c12d72e96bfe955bf72a152acc4c57,0x9393a3a99391d4c12d4f9443912d6b40,0x4c722d4c39f9397b0b0e39fbd9f93a43,0x91a1aa929291be92a4d4ce91812a113d,0x27218f292a29e92d4c4b2929a91a1292,0x212d2b720d4c2b7212dd9eb1572d9f93,0x4f928f71dc9cb6b2a6dd4cd4fa479497,0x4cba4f97d4cd96d4cd92d9f9d95d4cf9,0xd4bfc0d46d4c393948d4c0f9bad9f91d,0xc71d5bfd9f99d4cc0d394cd3ba39394c,0x7aba2d4cda2b6aca4cdac97d4c71dad4,0x72d298188d116bf31d6bda9d4c71d71d,0x12d1970b0d2988d9d4c7a32929f1f88d,0x116bd4c62a52a38f3be963d4c1972272,0x490cd4c04a0a4d4c3be96091e9ad4c26,0xe4c9b3905fd4c79ed4c494979dd4c1e,0x90a0a31962e4c2842c491e4c49fd4c5a,0x4a194a24a7073cdfddd4c0a3e4c0a0c1,0x940c4e4cb91e4c142c2073c5b3bdcd4c,0xa33e4c0a0c30a7988888880b82e4c4a,0xe4c2b0498a3c7e4c99549496e4caa34b,0xbe4c379ed4c197490aa9e4c0e499a3c8,0xc0aaa7dd1949ce4ca951954a7fd4c70a,0x36922fe4c0a19490a0a5979ee4c0ade4,0x1ed4a02f4a82f4c0a1f4c0a0f4c0a0a0,0x4c28d171cb98de4c4a4b3c6d2cd0f02f,0x41d2228d5d2cb90d1c224a0ad888884f,0x4c822df4c4a8bf4cb9af4c2e24a7ddb9,0xa0a205c7969259105c2aaa42cd6d88ef,0x8359590a0a305c22de4c0a0a3797d2c0,0x78dd53af4c835705c0a8505c0a405c0a,0xc40f4c045d58805c49c4d49bf4c49209,0x19498888a05caa405c09989cf4cf94f4,0x4b0aaa197df4c4a5f4c30a8d2c4a0a49,0x194949115c7f4c4a49015c4a0a3ba05c,0x9d2cd42c6df97d0eb6969315c259215c,0xd2c78f790a0a590a883b2bb05caa505c,0x1b415c0ac05caa83faef4cb98f4c379a,0x97b92f4c74abd2c56f4a4a2694a694a8,0xd56565ff4c519050b0b515c4ad05caa0,0x5c09005c2a9f4c13f4ca955d12f66f2e,0x39aaa15c190aaa34980b4b0be05caa70,0xc15c99363cb15c5d9aa7dd194aaa7498,0xc025ca9519599f15c9b39e15c1999398,0x6164951955a95e929e15c197929a9463,0xd3197931906f105c49e0d60915f15c19,0xd373c2a0c105c090d90d69595931b90,0xeb6959590e90dfb6990d1b1990d19499,0x9125c319425c2a0c325c90d90d8125c2,0x2525c492d999baf93a225cf933372b7b,0x2a1a425c5625c31dfa2b949249e9a969,0x5c3a0c42473c205c825c3725c2e9a97a,0x25c90d331b90d79334a0c305c79e0d92,0x90d390d3791b0e90d79573c305c490d9,0xc25c90db25c2390d90d5990dfb69a25c,0x5c7947933115a0c3b9a25c328d25c90d,0x88235c4135c6a0c4773c3939405c48f2,0x39535c31e396a0c0e393a43939b25cf9,0x90b30b59835c0e7980e794735c39635c,0x5c79535c3797929797a0c797929873c7,0x5c2a35c8a0c5ab9c25c2779879297993,0x5a40db95a5a973c5a5a605c64d731db3,0xd35c793c35c5a5a1b635c31e5a8a0c5a,0x8111]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := decSt W_tab 408 [0xa7bfaf12bcf,0x41c1995c959da3,0x41c091236c6fa6,0x4197ea1a6debd3,0x53a04da9b7efa3,0x3478a9059da3,0x51fb324751ebce,0x33706fdc6fa6,0x33706fdc616d,0x33702717bc0a,0xac966ddebd3,0x43851954a84da3,0x41c13895adada6,0x41c13899d35bd5,0x41c090da90e4b0,0x29419c24bfa8,0x41c093cf9135a3,0x41c091030c4070,0x29419c3e25e8,0x41c090daa7bbd8,0x41c090daa7bbf1,0x51fabe4dd35069,0x33702717bbe1,0x22d58d7926ccda3,0x41c090da90e475,0x41c091030c4059,0x41c09776b5505d,0x41977620ef505b,0x51fabe4dd35057,0x41c090daa7c0f0,0x29419c24c470,0x41c093cf9135a6,0x41c090daa7c0b0,0x29419c3e2ab0,0x41c090daa7c0a0,0x41c090daa7c0b9,0x41c090daa7c0a9,0x33702717c0a9,0x22d58d7926ccda6,0x41c090daa7bbce,0x41c090daa7c0b5,0x29419c24c435,0x29419c3e2a99,0x2941a04a809d,0x2927d1a6409b,0x41c090daa7c097,0x33702717c097,0x41c090daa7bc91,0x29419c3e25e9,0x41c090daa7bd04,0x41977620ef81c3,0x41c090da911681,0x29419c25e623,0x29419c277fd9,0x29419c24bf69,0x29419c24bfd8,0x41c090da9116f4,0x29419c277fc1,0x2941a033d5c5,0x2927d18f95c3,0x3370270115bf,0x29419c3e8bcb,0x2690de97e8b63,0x41c091030c451f,0x33704f7c451f,0x292e6db3db83,0x41c09776b55b7f,0x3376c3255b7f,0x41977620ef584f,0xa556d5f584f,0x41c090daa7bbe5,0x41c090daa7bbd9,0x41c090daa7bc01,0x51fabe4dd35205,0x33702717da13,0x51fabe4dd35209,0x33704f7c4209,0x51fabe4dd351f9,0x33702717bbd9,0x51fabe4dd35221,0x41c090da92349f,0x33702702349f,0x3751a7b143cbf61,0x41c090da90e4cc,0x29419c24bfc4,0x37524a99f18e457,0x3751a7b143cc429,0x3764eeeb40f7b76,0x29419c24c48c,0x3751a7b143cc417,0x22b624c4fc417,0x3751a7b143cdd93,0x37524a99f49224f,0x33702700e609,0x2941ed62931b,0x41c090f2d9023b,0x23dbc2034b3f173,0x41c274b918eb33,0x41c14bf0b80b36,0x41c14bf0b80cd1,0x41c090f2d85985,0x5324e977d1d94f,0x41c14bf0a9783b,0x29419c25683b,0x41c14d20437573,0x2942cbbf6573,0x635c79b13ebf173,0x41c14bf0a8cf4e,0x29421187f176,0x29421187f311,0x41c14bf0a8cf85,0x29419c24bf85,0x41c14bf0a8cf4f,0x342b3d18cf4f,0x167fd919bc6db,0x41c111dfc67cce,0x2941ed18f506,0x41c111dfc67ccf,0x33f12c367ccf,0x2941ed18ed0e,0x19e31746de,0x2941ed18ed0f,0x209752ed0f,0x29437dde2d73,0x41c091a903774e,0x29419ca64876,0x29419ca64a11,0x3370f573774f,0x41c090f2d859b6,0x41c090f2d9056b,0x23dbc1fbf5ffb36,0x23dbc1fbf5ffcd1,0x23dc64e6274594f,0x41c090f2d859bb,0x23dbc1fbf50bfb6,0x23dbc1fbf516b6b,0x29419c256b6b,0x167fdea785f73,0x23dbc1fbf50bf4e,0x167fd9168fb76,0x167fd9168fd11,0x16803f4e33f4f,0x29419c24bfbb,0x2a5d7d42bb33,0x42a2c84a99594e,0x29cf8cbb5b36,0x29cf8cbb5cd1,0x42a2c84a99594f,0x115a79709594f,0x41c090f2d85968,0x41c090da90e4bc,0x41c220d9831b33,0x41c0be04305460,0x2941b87b1958,0x41979cae6a5479,0x41c090f2d85961,0x22d58d7927bfb33,0x41c090f2dae859,0x41c090da90e45f,0x51fae4db4e5457,0x41c090f2d85e30,0x29419c24c47c,0x41c220d9831b36,0x2941b87b1e20,0x2927e9d6de39,0x41c090f2d85e29,0x22d58d7927bfb36,0x29419c340199,0x29419c24c41f,0x41c090f2d85e17,0x33703f485e17,0x29424a34af03,0x19e351b29b,0x29419c275327,0x41c090f2daed1f,0x33703f4aed1f,0x29419c24bf6f,0x19e2e47d2f,0x29419c24bf93,0x41c090da90f2af,0x33702700f2af,0x41c090f2d85965,0x41c090f2d87793,0x41c090f2d85969,0x41c09190c8af33,0x29419c970af3,0x2941b87b1959,0x51fae4db4e5605,0x51fae4db7e924f,0x51fae4db4e5609,0x33702700e691,0x51fbe09257394f,0x3370dd29734f,0x339d50a055f9,0xa7bfada5621,0x3efca8837eb33,0x2784ad8cb33,0x29e2e7a74f78,0x2927e9d72106,0x2927e9d9ab49,0x41979cae6a9747,0xa7bfada9747,0x29a94c18fb03,0x42c1a14aee823b,0x2927e9d7823b,0x23dbcc10ae28b33,0x42c385112e6b33,0x2b0bb0176b33,0x635c83bea1a8b33,0x42c1a14aedd94e,0x29e2e7b68b36,0x29e2e7b68cd1,0x29e2e7a74f57,0x42c1a14aedd985,0x2927e9d6d985,0x42c1a14aedd94f,0x13480975dd94f,0x2927eb1458f3,0x85096e98b6b33,0x41979caf26460e,0x2927e9d74f3e,0x41979caf26460f,0xa7bfb96460f,0x167fdd22e6503,0x29a8d6c4fcce,0x1a23a9e506,0x1a23a9dd17,0x29a8d6c4fccf,0x8780fefccf,0x2c2791262b33,0x167fd81bbb873,0x41979d7cdce74e,0x2927ea586276,0x2927ea586411,0x41979d7cdce74f,0xa7cc94ce74f,0x23dbc060d02d9b6,0x2927e9d6d9b6,0x23dbc060d03856b,0x2927e9d7856b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelNA s13_T 7 s13_d_7_4 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 3236 [0x2a2929705c93d045c29f35c38329e35c,0x35c2929735c39a0c129291a12929e25c,0x1740d72bf993a3a39aa3145c1983129c,0x5c0a0a11914b0a0a152c0a0a4245c383,0x98845c44445c39457948645c0a0a8834,0x4c45c39b45c39a45c30e39994393a3a9,0x79579a45c37979579545c29595595795,0xc29295b45c381152952951951955d45c,0x45c35a1b7b91b740d7745c5a23d5ae45,0x7999babad9aa0dd19097095ae45c5a8c,0x45c7949c4d49796925949aa49c5d3fa3,0x649304901949883c0055c008b194905f,0xdb4498155c794948d197979783c79490,0x8a3c89a83c905c892f25c4983c805c5,0x5c150c38d50519519190aa574f0055c0,0xc5bd549655c004bd4988355c5b83c503,0x79479d83ca05c8a355c8a49755c19c83,0x5c892b155c89f45ce83c39c05c4455c,0xc58de05cc9255cc95855caa3cf83cd9d,0x955c888a55c49655c135c89f94e2f955,0xc08265c390065c01b0165c0c4d99883b,0xc994e2f888665c49db845c235c84be55,0xc15c01b0c4d89089f9335c4465c0945,0xc435c150c565c0f55c0945c99a65c01b,0xc8a3c99c5d0549049065c888b65c5855,0x3b665c9930d89f9488075c0b05c99f65,0x99888375c4999a45c535ce15c30d250c,0xd99b3939c65c8aa55c775c9939775c99,0x5c4b55c1e394875c9b39375c19993939,0xab898975c39475c3993939c0d4bf4b76,0xc799c45c0e850d5b4c4b865c89c55cd9,0x5c9930d093cf15cf65c990b975cd9575,0x450cda5bf6a1bf965cc9d55cd75c99c7,0x81949e75c0aa19aa80b0b675c599735c,0x3ca978b26959b7949f65c19579619493,0xf75c794949655c7954969259790e499a,0x5c79075c4949579293c54954979085c5,0x75c1979794949619496925949bbd0518,0xc7979490b8eb69259794979069b79491,0x9498a2e4929285c7979275c35835c525,0x93b1b79375c19497979593c19497e937,0x5c3492979693c0b379790b0e7941e0b5,0x8b9285c090bf75c890b24b29385c7947,0x55e9385ce9575c749d45c0ee9793ce97,0x929a9675c54929a9a95e9529655c9295,0xc734949755c33494934949993c34949e,0x585c196619194967349775c333496485,0x929e9e92929015c33d18a9485c2919a9,0xa715c43d0e5ab9b9fa5ae929a9875c51,0x785c81793685c5a8b975c735a5ab93c5,0x29a75c53b0d6bf29815c24d818838329,0xde9e909985c7097e9885c09097685c29,0xaa685ce9e9b75c576b20d3bfe9915c34,0x5c19519594f55a94a4c75d35c193aa19,0x56b85c5a980b585c55855ce35c850ca8,0xc85cf35c8a9290915c75c4961655511a,0x29d75c3045c625c8112974d19190b329,0x4ba909c914ba93b656665058e9985c0e,0x9259391901999995e929a9c9fb192909,0xc9b39998b1939b15c997a3c9b3999606,0x68d88e85cc15ce85c30d3b6d85cd85,0x939d15c99f85c9b399968d0896b4391b,0xd295c30d30df15c175c99195c9b390e9,0x71d80d1b6dbda71d1b80d80dc9195c30,0x618a957af0b616ffd60b7af65353c30d,0x70d70d2373e2c2270d70d091a9295c49,0x70d595c70d495caa0c28af395c733219,0xc2603d895c2795c70d6b35970d3695c2,0x3a495c2995c2ba0c69259895c03d2395,0x2a595cf9f969fb6907339a9aa95cba3a,0x597252c7970d2197970d7a1a1a695c2a,0xc2b63dc95cca0c794949b95c796496b3,0xc6925e5d595b00c1949ac3c352c20d95,0xf9f4d44422d95c15ba0c5e5d8e95cba0,0x3ce95c03a8f4df4d0ba99b95c0a5c422,0x52c70d49193a5cda0c2a5cf4d1a5c24d,0xd1a5c25d3cf95c73370d70d375e2c9a4,0x59fb6919492f937d425a5cea0c4a5c70,0xd0b2a5c237d6e2cf9552c37d6569460c,0xfdd561b6a5c6517e2c56886a5c460c37,0xb3a5c2091a1afddfdd17aa9c95c2a88f,0xd28afaa5cbc3c1b0c90d760c7a5cfdd0,0xc290d90dba5c73232221990d90d23790,0x980b5cf9d9f939495cf9728ea5c28ca5,0xc22b5c9b3939f93d9f93e39ba5cf9d9f,0xc1be92a85b5c1be92a29ca5c2a7283b5,0x999339e929292a2b5c32e29e92a29695,0x9939ec3c9e2cd9d99999393987b5c721,0x999998ab5cd9d9999939399b5cd99939,0x8cb5cd9d99999393919fbd9d92e992e3,0xce9e90ea90e29fc3cae2c7219a932988,0xa92929e9e9a9a9292980c5ce9a929cb5,0xa929292b9b5c191ea90e29a93be9e9a9,0x2c5c05691e25979d194952232de9e9a9,0x8d01b99f92c5c051d025c5c24c5c32d8,0xc5cf904df96c5c2e8d04d1b991b99f9e,0xc5c2e3db1db1d9a3c5c8a8c5c9a49197,0xc22aa95a952a5c5c2e59c5ce3db1d9a6,0xd3aa5c795c26925903d02a89d50b7c5,0xaac5cba3af93af9ba5c4b0c90d6b3599,0x2ada5c69fb69511a09ca5c28b2739a39,0x792eb6b35971d3c90dbc5c079646622a,0x5c5b126eadc5c5b0c794949cc5c79796,0xc5c082d5c44d3c02d3c080d5c66218ec,0x4d5c2893a0ed3aec5cf94ba0ed0ed99c,0xa3790d90d5d3c8a3d3c491985d5c80ed,0x626887d5c8b0c90d4d5c27390d3fc5c9,0xc060910b5d5c261a60b6116dc5c6bb26,0x10b6d5c26091162669659fb691949ad5,0x9bb5932d2e23794a2be2c32d32d22609,0x4dea42fd5cea8dd5c32d28bd5c169bb5,0xaf93af939f9d9f94f90e5cea44bd5c40,0x5cf904df91e5c6904d3af94f9ec5cf93,0xfc5c9a3b1d3b1dcd5c9ab1d9a7379a2e,0x98b23e5c9ab1d9a1e5c69b1d3b1d3b1d,0x1be92aed5c2a89d2a69fb3b2a6091666,0x27a89d2a82e5c691a0912a1a091a2a29,0x3a69fb69ea5c404499f4d99692594e5c,0xd096946e5c696903593ad2d4045e5c00,0xd2dfd5c390d4cfa5c6d3cd2d4995c0a7,0xe5c225d05e5c00ba9e5cd2d87e5c3a59,0x5c02be5c8b5c400d5c7b5c0a5c69259a,0xd922f391a5c8a79a7e5c89ade5c692ce,0x5c6b2ac0df950dfa28e5cee5c4b0037d,0x93afe5cf99b5cda9dd6a3a5cc97a2a9e,0xf9f92f5c41f5c1b9999f91b990f5cbaf,0x943aba0b5cf95f5cf94f5cf925d3f5c2,0xc9f5c41b5f5c00f5c7f5c8947bf0ba03,0xcf5cd2d8af5c3a3ad2d0e5c391d4c1b5,0xf94b8f5c4b0df5cf94894b03a0f939f9,0xaf93a106cf9006c25df9ff5c2ba25dd9,0x6c0f9206cbb5c3b5b2f5c2d5cab5c0b,0xcd93baf5c8a3f5c0e398406c39994f93,0x5c706c9b39606c33ad91e5c0e39cb6c5,0xdf9bf5cf9a06c4f9891b998806c4b02a,0x606c23ac0df950df9c0df9c0df950dc0,0x5c6acb9bcb5cbaf98c06cf9b06cf9c0d,0xdca4cda2bcf5cc94f5cda888e06cda2e,0x6a2b706c1a3a6a6ada2d4c6a9b2b5c30,0x39a406c79a2e37ac5c9a79a3a95c9a2b,0xe3737d3cde2c7952c749316c33216c72,0xb5a8516c7724933506cde5c7749416c6,0xa31d9a1e5a9a716c31b731d9a8a4919f,0x79a8916c9a816c5a5a606c2331d9a1e5,0xc293be9888b16ce93e5c29cb9c5c516c,0x6c1a32929e932f295a5c15f0e292b216,0x5a49649694959594969f16c8e929fb70,0xc87949806c325a495a249231d7949492,0x879e2d226c495a2231d7949126c49026,0x9906cee5c3492879e2d2228d3cee2c22,0x695595956919498526c508326c22e2d7,0xcfa2726c265235dbba06c5525529d3c2,0x6c2a2a7bb0d2a826c56b0d9b20d65326,0xd8b0d9b20db0d9b20d12a3b2aa92b02,0xeb5c4069259926c038b0dbbb06c1a28b,0x969259b26c29d5cfb5c692a26c528a5c,0x49cd3cc52c50502a69fb6953b5cc26ca,0xd2bbc06c1e522d256959595fb6969519,0x2f5909690916969093309d26c5cb0c22,0x6c59109095625c093d4c4b5cfe2c094,0xc5c98f1b097a11ae26c6290909bbbbd,0x97a11a036c61c5c7a2af26c52a9a5c5,0x6c2a091bbe06c2618a9a9668136c68a9,0x36c56b2a522d557a1a7a5b5c436c2a33,0xbf06c522d51a1a557a8b55636c062c55,0xc51e0917afb6be92909736ccb0c22d5b,0x9bbb016c0e094d4c6b5c09162c091336,0x116c2112a112a51111a1a1181836c109,0x591ddd1414e23791825c121414112abb,0x4ddd22214ddd442287d411128936c591,0xd422d36c87dc36c4ddd412221b36cddd,0x6c4146c42046c444f36c44422e36c1dd,0x446c424f94f9f91b936c4439395e4824,0x9a9a11d746c9a11d646cdb793546c4f9,0xcab9a446ccb2ab9aed3cab9a2b1ba36c,0x46c1b2d2afd3c12a298a46c4946c2846,0xd2a2ab2d2a346c29292a2a888d46c2ac,0x7156c9f2c0e70d22b2d2a1b546c3b2b2,0xd456c70d2356c4e3c256c30e70d370d3,0x9770d37979f36c70d23790be0d556c70,0x56c79756c7979656c797970d10b59597,0xcb56ce5de0d63d103da56ce0d1156c88,0xa56c03d29b379e5d256c1e3c24e5d046,0xd18f56ce5d88c56ce5de5d59e5d5951d,0xf9366cf4d266c424f4d42166c4b56ce0,0xc56cf4d8f4d4ba39656cf4d356c466c2,0xd9a146c79370d88766cf4d8566c25f3c,0xb566c26f3cd56c70d370d37bf2c70d70,0xccf2cdb0cdb0c4206f22248b66c70d3,0x27f3ce56cdb0c40ddb0cb9fa5a756cdb,0x66c3792f937d06f428d66cdb0c2b666c,0xf2c37d37df9246c1076cfb6969460c4f,0xc1888176c37d0b2b766c237d37d456cd,0x346c876c183b176c1066cfdd1ef2c576,0x6c21afdd17a29856cfdd556cfddfdd2a,0xd2379003c70d70d2879276cfdd0b2b86,0x76c70da76c70d1976c595970d7233270,0xc5915971123237979121411c76c70d2b,0x86c4f939f9a76c48e76c42111290dd76,0xa8386c2286c39f939f931e39d76cf980,0x2a292a286c31e292ac76c2a8586c1812,0xd370e90d2224e3c786c2e3c90d156c29,0x8b86c28986c90d90d2886c390d90d390,0xe3c203c3e39356cf98e86c34b3d86c39,0xe39396c39296cf9196c3939096c39395,0x8796c1e39696cf936e39886cf98496c0,0x5ab95a6e3c303c0e5ab95a225a2271e2,0x6c2888996c0e5ab94b096c320e5ab95a,0xe29986c2a7e3c403c0b30b3f96c298d9,0xe293a6c292a6c2a80a6c29290b796c4,0x32d221e29a96c2a5b196c36e29556c2a,0xbb32d5932d5932d2e237932d2503c32d,0x11289a6c3e128a6c186a6c32d284a6c1,0x39f98da6c4f93904df94a6c48ba6c421,0x6c04df9f9fa6c204d9a6cf904df939f9,0xa6c9ab1d9a5a6c9ab1d9a1b6cdb7930b,0xd1293b6c222d2b6cb1d9a9afa6c2b1da,0x92a292a89d2a7a6c2a4b6c2a12a22d89,0x403d2344112189d2a2a0b0b6c289d2a2,0x5b6c1e48a6c4786c144956c224459eb4,0x79790d39e3c7990d8b6c4791117b6c48,0x6c79799b6c797914b0c797990d235959,0xbb6c79ab]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := decSt W_tab 408 [0x23dbc060d02d94e,0x167fd81496b36,0x167fd81496cd1,0x167fd813a2f57,0x167ea4295594f,0x2927e9d6d9bb,0x41979cae6a5470,0x2927e9d6d968,0x41979cae6a54bc,0x2ab7d0819b33,0x2954fb2ed460,0x19ef0c0958,0x41979cae6a5469,0x2927e9d6d961,0x15db52bd7eb33,0x2927e9d96859,0x41979cae6a545f,0x2927d18f645f,0x41979cae6a5457,0xa7bfada5457,0x2927e9d6de30,0x2927e9d6de7c,0x2ab7d0819b36,0x19ef0c0e20,0x2927e9d6de29,0x15db52bd7eb36,0x19d2c4f199,0x2927e9d6de1f,0x19d2b5b41f,0x2927e9d6de17,0x69410de17,0x1a80c59f03,0x2927e9d96d27,0x19d2b84327,0x2927e9d96d1f,0x694136d1f,0x2927e9d6d99c,0x2927e9d6d96f,0x19d2c4ecef,0x2927e9d6d993,0x41979cae6a62af,0xa7bfada62af,0x2927d18f72fc,0x2927d18f72cf,0x19d2b84ccf,0x2927d18f72f3,0x2927d18f72af,0x67bc972af,0x2927e9d6d965,0x41979cae9a924f,0x2927e9d6f793,0x2927e9d6d969,0x4198986573394f,0x292887c72f33,0x2954fb2ed5f9,0x19ef0c0959,0xa7bfada5605,0xa7bfb0a924f,0xa7bfada5609,0xa7bfada5691,0xb77b1e3394f,0x33a568d5f9,0x41c1995c958f98,0x2942421bf9c0,0x41c091236cdc06,0x41c091236f6649,0x4197ea1a578a4b,0x41c1995c960073,0x41c091236d4ec3,0x41c1995d171873,0x41c2411beee633,0x2ad812ed6633,0x41c1995cc34636,0x41c1995cc347d1,0x433d057cd3e153,0x41c1995c967cc3,0x29419c25acc3,0x41c19a6bcd8573,0x2a3162cc0573,0x1ae1eda573,0x41c1393ba4d973,0x41c1995c958f4e,0x2942421bf976,0x2942421bfb11,0x29419c24bfdd,0x2a3053940f53,0x3478a9058f4f,0x41c09124aef573,0x41c091236cd276,0x4197ea1b0b6753,0x41c3909a462633,0x41c09123edea76,0x41c09123edec11,0x43851954d5f633,0x41c13895db5636,0x41c13895db57d1,0x41c091236c6168,0x41c090da90e4a8,0x29419c24bfa0,0x41c091236c6171,0x15dbb9f9f7633,0x41c091236ef059,0x41c090da90e492,0x4197ea1a57145b,0x51fb32473b1457,0x41c091236c6630,0x41c091236c6668,0x29419c24c468,0x41c85a71c00636,0x41c091236c6639,0x41c091236c6629,0x22d58d7929a7636,0x15dbb9f9f7636,0x29419c527c99,0x41c091236c6652,0x29419c24c452,0x29281a6ae61b,0x41c091236c6617,0x33706fdc6617,0x41c091236ef55a,0x29419c27535a,0x29281a6d7523,0x41c091236ef51f,0x33706fdef51f,0x2941e90f2159,0x4197ea1a5773fb,0x29419c260f93,0x29419c24c039,0x2941a0340401,0x2927d18fc3fb,0x4197ea1a571c4f,0xac966c71c4f,0x33706fdc6165,0x33706fdc6169,0x33eabc8d15f9,0x41c13895ae8993,0x41c13896f2bdb3,0x438519bde66f76,0x438519bde67111,0x438519bde8fb55,0x43851954a92993,0x29419c25a993,0x43851955ed5db3,0x29419d69ddb3,0x43851954a83f4e,0x2a5d8d624b76,0x2a5d8d624d11,0x2a5d8d64d755,0x29419c24bfdc,0x1f7f8a1183f4f,0x41c13895ad9f68,0x41c13895ad9f58,0x41c090da90e4e9,0x41c13895b02e59,0x41c13899bc845d,0x41c090da90e4cb,0x5306105f35e457,0x41c13895ada430,0x41c13895ada420,0x29419c24c4a9,0x51dbf8e52def76,0x41c13895ada429,0x22d58d7fbaaef76,0x29420562f5d9,0x29420565801d,0x29419c24c48b,0x41c13895ada417,0x3417e21da417,0x294205680f25,0x29419c275393,0x41c13895b0331f,0x3417e220331f,0x2941a033aff3,0x41c13899bc8f7f,0x3417e62c8f7f,0x29419c24c07f,0x29419c24c03a,0x115a77ec1e621,0x49c158e3c44bf4e,0x41c090da90f460,0x41c090da911c38,0x41c090da9102b8,0x41c090db336f8e,0x41c090dea50289,0x41c097524e128d,0x419775fc88128b,0x51fabe296c1287,0x49c158e3c44bf68,0x2e471ead07b73,0x29419c2777c9,0x2941a033cdcd,0x2927d18f8dcb,0x41c090da910dc7,0x337027010dc7,0x41c090da911c28,0x41c090da9102a8,0x41c090dea4e909,0x419775fc87f90b,0x51fabe296bf907,0x41c090da90f4b5,0x41c090da90f4ac,0x41c090da90f498,0x3d0f19802fb73,0x29419c275e49,0x2927d18f744b,0x41c090da90f447,0x33702700f447,0x41c090da9102c1,0x41c090dea510e1,0x41c097524e20e5,0x51fabe296c20df,0x580cf9ca1fb73,0x29419c278621,0x2941a033dc25,0x41c090da911c1f,0x337027011c1f,0x66ed39537b76,0x41c090dac1224e,0x41c090dea4f761,0x41c097524e0765,0x419775fc880763,0x51fabe296c075f,0x41c09424943561,0x41c090da9102a1,0x29419c276ca1,0x2941a033c2a5,0x2927d18f82a3,0x33702701029f,0x29419c24ff0b,0x19e2e4bccb,0x29419cf79073,0x22d58d7926cbf51,0x15db53bf77d11,0x15db53bfa0755,0x15db52bc8af53,0x15dbb9f71bf4f,0x29419c25254e,0x3d76e2c2194bf4e,0x51fabe296beddf,0x41c091e1b2ba59]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelNA s13_T 7 s13_d_7_5 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 3289 [0xd886c488fb6c45f3c4ae3c0ed488cb6c,0xc6c23a0ed4ba0ed0ed9a6cf9399b6c0e,0x6f3c5b6cbe3c90d79390d884c6c0ed82,0x8c6c90d3b2c6c2390d3790d90daa6c9a,0xc7f3c6b6cce3ceb0cac6c22ac6c8b228,0xc6c240deb0cb9faeb0ceb0c5aab6ceb0,0x86c17b6c121ec6c111288bc6ceb0c2b3,0xd8379fc6c4111b2b4c6c21a1e1bb6c19,0x1b2b5c6c21112a1a86c1121fb695b122,0x10b595979791d6c23793940d6c443b11,0x439f4d3d6c792d6c794b30e79390e794,0x9869ba6c3794bbe76c4421e425d46e5c,0xd6c4443a447d6c2485d6c444d6c4fb6,0xd6c4c86c9f3c4266c439448d6c46e5c4,0xd4ed6c4dd6c6946e5c34cd6c593a4889,0xf25cd86c39f76c0b8f3c40b166c43976,0x8d6c4f0d8888fd6c393a4eb4ebca6c39,0x466c5959a0da0d4e6c23791bf3c4a0d4,0xa0d10da0ddb6c035ca0de86cbf3c4a0d,0x2e4238e6c4794f86c4e47e6ca0d85e6c,0x6c9a39ce6c39397934148ae6c4599e6c,0x1af1e39566c446c3b5e6c3fd6c392b5d,0x6c289fe6cf94237dee6c39de6c4399af,0x1f6cf90f6c2d66c096c50d666cf98b6d,0xed3b6e6cb91e6c50dad6c5a2d6c89c0d,0xc50dde6c450d50ddf3cb03c1e50dc1d7,0x3c16aaafc03ccb13b2e6c83f6c4412f6,0x86d13e6c6a2b7d6c2a293d6c885f6c90,0xf96a2bee6c46a196c1e6a866c546c80d,0xbf6c39af6c3949f6c135c3a439398f6c,0x39f9f9df6c39cf6c39793939235c3939,0x7c2f925d25df9ff6c7bff94ef6cf939,0x7c4296c086c8207c44f94107c25df90,0x948807c448607c44507c44ba44da6c44,0x8b207c47bf48af6cb07c4a07cba47bf3,0xa43a4fbea6c39335c396c39186cd07c4,0x3a4a0da0d317cf939135c8888e07c393,0xf6ca0d0c6c435ca0d496c417c47b307c,0xc417c4d07c44ff6c717ca0d8517ca0d3,0xc48b17c44a17c2e4f94917c4817c4596,0x7c39e07c394b007c2e39e17c1e394d17,0x7c39398f17c3393a1e392c6cfa6c4b51,0xcf9f9527cbabaf9398327cf94766c812,0x17c250d3c6cf950d696cfbc1df96b707,0xf9a27c1bc0dc0df98827cf98627c50df,0x635c0e50d4b617c50d017c50dc1dcf6c,0x27c50d50d027cc1d250d3af90e50dc1d,0x4b117c4037c6a8e27cf939d27c4baf8b,0x127c11e6a4c6c0b6c80d735c6a796c4b,0xddf6c6a637c6a8437c80d88137c6a8b,0x3a1e6a896c80d286c6a217c6a5b107c8,0x333966c746c9a6a6a4b2b227c80d1a6a,0x937c1e3837c36c6c9a004cd03c79737c,0x79335a8b37c87933a37c9ae17cce6c79,0xc9a5aa37c9a5a5a9ae37c7731d9ad37c,0x47c0e5af37c5af17c25a7c6c9a5aa66,0x5b31e5a104ce03c7e5a9a147c75b5a9a,0x647c9a8447c7938247c5a5a027cde6c2,0x98c6c2b6ccaff03c1e29b37c3847c298,0xe29d47c29888947c0e29247c127c11e2,0x7cee6c1a0b31e29c66c846c0e29c37c2,0x4221e421459eb869243429292bf37c22,0xb5959796b379f47c4e47c42d37c4442,0x327c3795a79e2d0e795a87987925a791,0x257c79e2d797935a2157c79057c79879,0x379e2d79e2d22404c013ce2d79e2d222,0x6c37988557c48357ce2d7922427cfe6c,0x35dac6c235d2504c35d2595935d692ac,0x7c8957c221857c35d2e37c527c22d35d,0x8b57c2a2a120dbc6c2a996c1857c0935,0xb20de66c2a7a7a2a292b057c2a2ae47c,0xfa5a8ed20df37c627c220da96c2a61d9,0x67c8928e57c222d57c113c40db9fb0c,0x47c0f6c26d6cfb0cfb0c213cfb0cfb0c,0x67ca35c40db95afa267c8ed167cfb0c0,0xc20e5ab35ce2db91e5a9ed5a222e57c3,0x2f57c28767ce2db9e2d88467c5a5a827,0xce2db9e2d804c313ce2db9e2d22e2d22,0xc113c8a67ce2db9927c1f6c22a37c967,0x2235d22067c40db935dfa5aa35c88c67,0xf67c35d147ca27c2957c0e35d904c35d,0xda67cb9477c20d377c5a88077c2cc6c,0x7b61dc35c20dd04c413c20d2af67c4bb,0xc7b61d88677c2a577c20d247cb27c11e,0xd83f7ab0db0d2a5b467c2a167c20d977,0x20d20d347c61dc27c2f6c1a3b24e7b61,0xc447c2e4b96c2e41459eb44a77c23344,0x12af10d376c10de1dc77c1b77c114077,0x10dc96c42af59e77c10dd77c576c2379,0x10d10d177c547ca0d3f6c10ddc6ce35c,0x7c32e79817930b59597979087c2f77c4,0x7c4a46c22d2a7a18187c1179277c79d2,0x9587c12a22d379d96cf04c22d576c838,0x2d22d2957c647ce27c22d22d26bfb696,0x13c187c181b77c11a117a787c81687c2,0x7c1377c747cf27c114b6c1f35ce96c17,0xb46c29aed591a169b87c833a87c81888,0x3b6c11bd35cf96c29486c11b513c476c,0xa1477ca57c847c29037c4f6c591ec6c1,0x1e46ce87c11d87c11a111c87c1298111,0x6c880bd87c11677c947c5f6c4110a6c1,0xa6c1497c10d397c876c2a29297c10d67,0x1597c110d777ca47c7e6c6f6c10d10d1,0x9337c791181797c1181f87c1a111697c,0x437c2112a112a1298118897c111877c2,0x97cf46cb97c22da97c2a1097c12ab47c,0x17a7a0a7c22d29f97c2a6c22d876c88c,0x3a7c8181a7c122d857cdbc47c537c22d,0xa97c129797c11be87c17a5a7c14a7c29,0x7f6c1a11a13a6c29db776c056c29bed8,0x17a7c50511556a7c977cdbd47c29637c,0x1212520a462c583833887a7c4058a7c1,0xc118aa7c1b9112245c19a7cc13c16a7c,0xc8a7c51d3ba7c123c7a7c3aaa7c51ca7,0x36925949790a0a1979da7c17b40d223,0xa8f1b91a8ff1d8fa7c794949ea7c7979,0x7c181b7c191d11b911345c1da7c1d13c,0x45c22b991d1913c22b991d41dc3f113b,0x7c12291db96b7c41d84b7c22b9122211,0xc458b7c57bf0d44b7c4455212662c57b,0xaf0d895b7cf91b7cf0d0f0d445c99ea7,0x3c862c0a0a491988ab7cf0d9b7c103a3,0xb7c1aa330a76b7c9a2b7c0a30aa13ce1,0x62c101fb695b1259619495188db7c0a9,0x290c10c7c830c11bab7c11645c1f13c9,0x745c7fa7cb13c023c52d269290c6952d,0x480c7c52d1bbb7c10940d40d52db979d,0x11bcb7c117b7c2a2e10b7ca62c154615,0x3c7ce8d3951155584b32c7c83551c7c1,0xf0d79159149373cb3aba3af951155e3d,0x5c7ca0d4c7ca0d5a0d55569219491544,0xc417c7c4eb46c7c479451e48b7c18925,0x19c7c001523c9b7c8a7c7c8a4c7c48c7,0x7cc91545723cbb7c898c7c895c7c623c,0x91b99e2f8cc7c845cbc7c3aac7ce2fcb,0x7c80d7ca0dfc7c59c7ca0d945cec7c48,0xbec7c4d7c03a0a0d3d7c02d7c89f94cc,0xad7c488d7c4447d7c41b3d7c4dc7c484,0x7c33a0e39d96c5c8d7c8afc7c3939994,0x89f96a0e7c99fd7c0ab7c488cd7c39bd,0x896a1e7c6abd7c53a0e6ab45c9d7c48b,0xa50d50dc45cd95b4cad7c890d7ce8df9,0xc46a3e7c46aed7c42e7c50d3bcd7cab3,0xadd7c53a6ada7c5c30d1bfc91d7c44e7,0xc0b32979a2986e7c8a491931b2e7c6a6,0x5a1b75ae3d7298e7c29bd7c530e29823,0x39e7c5aabcd7c51d35a5a923ceb7ce6d,0xcfb7c2cd29a93be7c329ae7c79295e7c,0x555965959669e7c2929dd7c5329e99c5,0x555692bb5194955b90950955bed7c595,0xb6925949de7c05ce7c10d6e7c59c7cbb,0x1e515111ee7c7949fd7c37949294919f,0x9fe7c70bce7c890c0c26956b5b0e7c51,0xd5b1e7c51d520d20de45ca23c5b20d0,0x1c0c2a7bb97b5b20d80f7c097b5b20d2,0x144420d20d5b2e7c551de93bf1c7c3cd,0x3e7c3797915937940f7c41ae7c3e4559,0x970955b4e7c56555661a5661f7c79179,0x94a219244c7b0eb90e3b7b28b28b2090,0x3f7c4a7949492f7c79076925949b62c7,0x24f7c32d1949c62c32d259344c8b215d,0xaea2098f7c79d32d885f7c0932d05692,0x4c42d45f7cbd5c992f7c52f9ea29f7ce,0x2ce0f49198cf7c42d8af7c20ba009d44,0xc2aa771dd544c4a36f7ccd5cb23c4ad6,0x9c23cb9b8f32d594b32d8ff7c4a2baf7,0x98108c27d1bbf7c21fafa91d644cb937,0xdd5c0909c8fadf069698b259cb194920,0xc093f7c09072cf0f56509090b1bcf7c2,0xb209090b1bdf7c20917d090918f7ced5,0x7c8a789aeaea42dfd5c9f7c694209698,0x9095f984b000962fbf7c4fa4b952faf,0xe5c0ba4f9408cba308cf9372cdf7c1b,0xaf9808cf98608c2f9f9508cea41b99f9,0x96c5cd98a608cd999ba2b508c0ba0f9b,0x8c04d04d4c08cd98a08c7bad9d91e5c3,0x8cc0d1ba08cb91bc0dc0d394bfc0d470,0xdaf9f9cb890ef94018c99f08c0cf7ce0,0x8c89118c89dadaf989daf90bb08c2ba,0xda0bc08c5ba2e5c6a7c5c30d5bfdac98,0xcb9731d31daddef7c41f793b1db1d3da,0x7e9e99a3418c9a8a4919318c31d6ba08,0x518c7e9e99a7e9e95bb08c27e9e99a9a,0xbc08c573e5c299c5cd8f008c51fe9a97,0x8c2b91b0eb9fa0eb9379b942b59e9e95,0xcf8d89d89d1fa1fab0d1b9fa1bb93bd0,0x618c0b0db0d3be08c5b9296bf672c208,0x908b87949f08c72498792eb696925949,0x8b2b92b018cb90951e2fb6959221949b,0xb0864c099718c512b118c265551a5666,0x55c99718c99490e8920d6c004444901,0x4949c90b30d89896b44391b008a1919,0x91818c68d692bb591111906064919061,0x7979818c4974934919491b049049660,0x79794179fa7931e0b59918cd9798b19,0x8909f45cb99b4c7d9d92698a18c794b3,0x55c65995490ba18cd9bb70155c3e1cab,0xd6c01f30d1b3b2a1ab4ca930dd18c562,0xd6c4f0d4455e5c444280b918c8bd2b03,0xc439bd6cc9c98b898950d9d6c8a39398,0x9419495906dd6c4f0d6e5c439f4dcd6,0x9a33939491966094e18c86925904ed6c,0x94b30fd6c7e5c39964c398ae18c4c7c7,0xf095c7c79b4cbb50dd2dd2d2698f18c3,0x5056128c50df18cd2d40d0a64c9b89eb,0x94ad3b2aa9ab4c16a228c562e6cb64c6,0x9892128c6a028c6a1a03e6c9e5c6a6ac,0x1219496906c9c98b44c0d8ad9ab89ca8,0x28c9a39a7d949196621328c896902591,0xa0e2b59528cd9428cbb709ad64cd98a3,0x52628cb9428c25db90e64cb941b9379f,0xa02a2ac912a0b2a3b2a728c56f64c650,0xdf0d9945d8a3c5005caf0d2a8528cda7,0x68928c42df0d828c08909d744c42d4f0,0x55928c00898942d44f0d8a8a828cc93b,0xcaa174cc28c4919355c1949b28c49190,0x988d28c574c6af05e6c174c8a79a34c7,0xd10d0455cdaf4fab93791dafa0da0d5,0x89b95c7c7f45c09eaf62d26981bd28ca,0x65338c05050b0be28c62dd1d0555ceaf,0x491e019080bf28c0bf507e6c09515a95,0x38c7949490797964989494496eb69259,0xb66c7c148e6cbe5c64989494497e084,0x9490590938c6838c89738c4638c49006,0x191b38c44a38c069e6cce5c46fb6921,0x38c7c7cae6c8ad0d1e8a49198a191949,0x3738c4793e4eb4448a88c38cab079a3a,0x8c89438c2e8921b8989411bc38c404b9,0x6663b689090bd38c89089b38c8c7c783,0x6091e38c8b060b6116938c6538c65091,0x755c874c048c896b43908a39198b1999,0x74c0774c0248cb28c148c9b391b01939,0x19994930dc7da9918c148cc94ba98]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := decSt W_tab 408 [0x29419cc9de59,0x3d76e2c21974e59,0x2941a4479de5,0x2927d5a35de3,0x41c090dea4dddf,0x33702b14dddf,0x292e494c7443,0x41c097524df43f,0x33769ebdf43f,0x419775fc87f10f,0xa5548f7f10f,0x29419c24bf60,0x41c090da9884c5,0x41c090dac12717,0x29419c24dd96,0x41c090da90e471,0x41c090da90e461,0x41c090da90e489,0x51fabe296beac0,0x3370270884c5,0x51fabe764eac57,0x337027312717,0x51fabe296beac9,0x51fcfc5b1e8457,0x51fabe296beab9,0x51fabe296beae1,0x41c090da90e457,0x41c090da98acf5,0x41c090da98ad3b,0x41c090da98ace0,0x49c158e3c44c430,0x2e471ead07b76,0x41c090da989320,0x29419c24d420,0x41c090da98baf8,0x41c090da98a178,0x41c090db337470,0x29419c2f1689,0x2941a03b6c8d,0x2927d1972c8b,0x41c090da98ac87,0x33702708ac87,0x29419e41c4f6,0x20487bc4f6,0x41c094c2755417,0x33740ee55417,0x41c090da989375,0x41c090da98936c,0x41c090da989358,0x3d0f19802fb76,0x41c090da98bae8,0x41c090da98a168,0x15db53bf77b80,0x29419c2efd09,0x2927d197130b,0x41c090da989307,0x337027089307,0x580cf9ca1fb76,0x41c090da98a181,0x15db53bf77b99,0x29419c2f24e1,0x2941a03b7ae5,0x41c090da98badf,0x33702708badf,0x41c090da98a1b8,0x41c09424943a29,0x41c090da98a1b0,0x41c090da98a1f1,0x15db53bf77b89,0x41c090dac12729,0x41c090da98a161,0x29419c2f0b61,0x2941a03b6165,0x2927d1972163,0x41c090da98a15f,0x33702708a15f,0x29419c24ff0e,0x19e2e4bcce,0x29419cf79076,0x2945027e6d76,0x22d58d7926cc419,0x15db53bf781d9,0x15db53bfa0c1d,0x15db52bc8b41b,0x22d58d7926cc417,0x15dbb9f71c417,0x29419c274e59,0x33702700e457,0x2690de97e7b76,0x41c090da9887df,0x3370270887df,0x29419cfa2119,0x2690de97e81d9,0x19e2f139e5,0x19d2bfe1e3,0x29419c2ef1df,0x204668f1df,0x19d6cc3e43,0x2941a03b4e3f,0x204a754e3f,0x2927d1970b0f,0x67bd10b0f,0x41c090da9884c0,0x41c090db0ad057,0x41c090da9884c9,0x29419c24c431,0x41c09242d84017,0x41c090da9884b9,0x29419c24c421,0x41c090da9884e1,0x29419c24c449,0x3370270884c0,0x3370277ad057,0x3370270884c9,0x33718f484017,0x3370270884b9,0x3370270884e1,0x29419c24c417,0x41c090db34286b,0x29419c25782b,0x41c090db336f8f,0x337027a36f8f,0x3d76e2c2194bff0,0x269144cf8bf4f,0x29419c24bf6d,0x41c090da90e935,0x41c090dac12251,0x41c090deac7989,0x29419c275339,0x51fabe29738985,0x51fabe764eb11f,0x33702b1c7989,0x41c091e2d95a91,0x29419d4dee91,0x41c091e1b2bf1f,0x33712e22bf1f,0x3d76e2c21985089,0x29419c285089,0x3d76e2c2197531f,0x269144cfb531f,0x19dae03303,0x2941a44f42ff,0x204e8942ff,0x2927d5aaffcf,0x67fe4ffcf,0x41c090def39b9f,0x41c090deac7985,0x29419c275335,0x41c0912b87a11f,0x29419c578c51,0x41c090deac7979,0x29419c275329,0x41c090deac79a1,0x29419c275351,0x33702b639b9f,0x33702b1c7985,0x337077f7a11f,0x33702b1c7979,0x33702b1c79a1,0x29419c27531f,0x292e495e38cf,0xcf39838cf,0x2941a033af95,0x41c0979f30b77f,0x2941a063e255,0x2941a033af99,0x2941a033afb1,0x33769ecfb285,0x3376eba0b77f,0x33769ecfb289,0x33769ecfb2a1,0x2927d18f6c65,0x419776496ab44f,0x2927d1bfa253,0x2927d18f6c69,0x2927d18f6c59,0xa5549049e05,0xa5595dab44f,0xa5549049e09,0xa5549049df9,0x29419d7e314f,0x66f39ccdbf4f,0x41c090dac12265,0x29419c24ddad,0x41c09242d83b65,0x41c090dac12269,0x41c090dac12259,0x41c090dac12281,0x41c090da91788f,0x41c090da91326f,0x41c090da91d037,0x33702700f117,0x41c090dac122ab,0x29419c24bfab,0x41c090dac1227f,0x29419c24bf7f,0x41c090dac122e2,0x41c090db42ad0f,0x29419d06cfa9,0x41c090db42ad29,0x29419c252edb,0x41c090da92d3ff,0x33702717bbcf,0x41c090db0d55cf,0x29419c9eab4f,0x41c090db0d55d9,0x29419c250d63,0x29419c9eab59,0x41c090dba5bccf,0x29419c256d03,0x51fe2b97287605,0x33724d8e9605,0x2047b8314f,0x51fabe764eae05,0x3370273128c5,0x337027312265,0x51fcfc5b1e8605,0x33702700f5f5,0x51fabe764eae09,0x337027312269,0x51fabe764eadf9,0x51fabe764eae21,0x51fabe764f408f,0x33702701788f,0x51fabe764efa6f,0x33702701326f,0x51fabe764f9837,0x33702701d037,0x51fabf44c3d009,0x337027b2ad0f,0x33718f4acc09,0x33702700f5f9,0x33702702d3ff,0x51fabeefc0c1f9,0x3370277d55cf,0x3370e95105f9,0x2046d8ab4f,0x51fabfe2a4ea21,0x33702815bccf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelNA s13_T 7 s13_d_7_6 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 3047 [0x199939a74c348cd99b0e391999998a19,0xb3a74c8a974c49548cc28c448c9b398b,0x3c4cdf72cdbd28c31d428c39397931e4,0x8c5af18c0ebb71ebb78648c499b74cc3,0xa8a80b648c8999c74cd33cc1d76fdbe2,0x8b48c533cd94cd74ce33cdbf28ca48c8,0x9f80d86fe9528c29028c448c30da5da9,0xb9c0dc0db9fa50d8748c5b99ee6c71d2,0x4f74cf33cc1d1fddb038c5aa18c0e50d,0x33c1084c043c1138ce48c4415b648c89,0x2f80d5adb0d628c29b18c1ecb18f48c7,0x3c09238c158c8989094b748cc94370c8,0xce9c18c0eda2a098258c833c09284c14,0x49563b848cc989fcd96f71dd7d20d128,0x48ca28c01aa3c61b0910669696259619,0x9558c63b6a28c3b6650928c458c60919,0xf1b2ba48c053f6c855c0c989f94658c9,0x443c699858c006484c338c758c00495a,0xa58c30d0ec95c9c9da5af958c0024f6c,0x48c60c95f6c3b228cb58c5c9dac96ac9,0xe58c30dd58c6584cc58c3b66c951b2bb,0xc93b61b2bc48c0bf54af6f6cdaf58c6a,0xcc93b630d0b30d5168cd18cc58c6068c,0x54af006468cc93b67f6cb58c933c8268,0x998668c0265c568c568c9b39928c3b6,0x9408c4968cbc7c9f6c1b0868c00b165c,0x68c4393a499af6c444398888a68c689f,0x98f68c39397939bf6c0f5c39465c9946,0x91b01b01b099565c99768c99c4d0e89d,0x178c9b39491b03939a68ca55cd99b393,0x79390765c394b68cb55cc0d6d4c0e394,0xab89c68cc55c50dcb4cd9ab898278c39,0x55c99578c684c0b278c0ed90865cf68c,0x30dc9da7d4c6adb4c88678c965cd68cd,0x391e1b2e080b178c44d148c0df6c078c,0x6e0a78c9b39978c8b19896b4398896b4,0x48b78c998b1904398896b48899940e1b,0xdc9c9f78cc9e78cc9a78c0d78cab8939,0x7c471d80d0b30d8b080d871dc980d30,0x4b07c7f5c44088c044a07c447bf4399,0x444a0d8f5c444f948288c4188c64f94,0x4d07c9f5c4588c0488cec7c42f5cc07c,0x88cfc7cd93f5c39391b08788c4688c40,0x9898988c0e390e07caf5c39688c39391,0x88c9b89f68c288c0d7cd9cb4cd2dd2df,0x1d7cc64c4784cb88c50d988cd2d50d07,0x78cda4f5c30ddb4c88c88c117c3b388c,0x89b88c6aa88c6a6a0217ccf5c6a6ac90,0x198c2890894098c2d7cdf5c89f88c089,0x3d7cef5c0508c2f5c0e89f989398c898,0x98c608c393f5cd91b0698c898498c890,0x25d4898cd9798cd9d90ff5c498cd9d91,0xcb9c0d0598cc0d4298c708c396d4c25d,0x882b1b398c808c074c89f9998cc0d798,0xa8898ccbda0006cdac96a4f5c30d7d4c,0xe85c508cec7c62da0d0a65cd98cd98cd,0xc82a8c1b0faf0888e98c6894d7c417c0,0x8c8ad9608c39fc7c84a8c99c65c99a55,0x9b55ca0da0d4886a8c3afa48c0517ce9,0x81b6a8ca0de48c0d65cf98c4c0d708c3,0xc0e65c0a8c8950d0d7cd9c55c62df989,0x8c0ca8c0c91a8cfaf00b0b7a8c62d158,0x8c55af0717cda808c6a1d7c30dd55cda,0x4fb4c68d9989f94eb4c0488c1e080b8a,0x8888ea8c06d7c817c095c065c898d4c,0x206c868c065c894b8c43b8c3e0588c00,0x897b8c485b8c0089908c40b5d7c4917c,0xc04a17c306c443a4f94eb4c000888b8c,0xb8c08989baf94f9894b0008cb8c44bb8,0xb688c7b997b9999fa8c0990c8c89898e,0x8cab0d9eb8c39bb8c8d7cb17ce98c8ac,0x4fb8c47b8c4fbf98c4598c2e48a881c,0x98b8c89fb0a8c89788c1e89481b1c8c4,0xa8ca28c0890b0b2c8c89089cb8cad7c8,0xcc92b8ccb888cc9584c7c8cc9c99b8c1,0xc980b3c8c60c90c8cc9db8cd17cc9ab8,0x28c8ad99b39398a3af7fb33999994919,0xb3b2a16ac944d5afc9568c8c9b390398,0x9c8c3a8c2b6a8c8c06adac96a0b30d1,0xc8c9b398b19896b40e39775c9999775c,0x5c30d30d875cac8c3b998bc8c99175ca,0xd30d178cda30d6a30d0b30d30ddc8c67,0x99b0e39999971d80d89980d30d830d80,0x8c5a8c9999fc8c9b3999490398aec8cd,0xce39cc8c1d8c9b3919fbd99b1e398a0d,0x393a3999394cda08c1c8c6a8c4cd798c,0xd7c2c8c7a8cc1d988cced9882d8c4cd3,0x4c375c9981b2d8ceb7d9bad9fbd9c1dc,0xc3c8c8a8c1d8c30dd98d8c397d8c8ae7,0x8c30d0b3d8ca96a71dc08c80ddd7c127,0x830d80d30dfc8c30d71ddd8c80d8889d,0xb99ed8c80d227c706c71d898c80da88c,0x50dc0dc0d6d8c71d4d8c80da98c8c6a3,0xc1d975c4c8c9a8cc1d278c3e50d3ec0d,0x184c4b48bb2d8cc1dfac0d1bc0d3ac0d,0xda75c5c8caa8c0e6ac0d2e8c391e8c4,0xc80d883e8c6a6aab3d8c16a370ce08c8,0xd9d4c370c998c80d378c4e6a370c6e8,0x4cf9890e8c370c4d8c80d1a0e6a3a1b8,0x75c6c8cba8c0e1b50d8e8cd97e8c8938,0xd889e8cdada8b5d8c096afcd2e7c71db,0xd0c4cfcdb88c71d478c4edafcdce8c71,0xc9da0e8cfcd6d8c71d7a2b6adabada71,0x684cc75cde8c30d0bfc9bc2cca8cbc2c,0x7cd27c30df65cda8c9930d89f941c4c0,0x8ee8c30dde8c295c4b1e8ccc8c49993e,0x91b99990f8c1c4c0784c4e7cf27c6a6a,0xc63a6aed7c037cd06c6ad75c7c8c48b8,0x9f941b994b0f9118cda2b6a8e8c6a7d8,0xc6ac88c30d678cdaf98b8d8c2ba0ef98,0xc137ccbe88c3f8cc92f8cdada1f8ca98,0x8cc96f8cc984f8cc97b4b7bad8c68928,0xc6af2fc9678c4b7bbd8cc950237cc97f,0xc6175cac8c337c9f8c30d3b3f8cdaad4,0x1b80d30dc9af8c878c30dbb4b5e8cdc8,0xf2fc9c88c71d80d30d30d59980dda71d,0xc016c0e6a3b4f8cdae06ccf8c30dbf8c,0xc30dad4cc9a98cce8c6acd8c66a6a637,0xc0a28cda7bdd8c6f9da116cda2b6ae06,0xda2b0e6a30dee8cc90bf89f946a99175,0xd49692595190984c1900e492b6aed8c5,0x56485c6519496521d00dd0d5048c5500,0x44d148c19296be9129c996d29a996da9,0xb611656fb1966196df8c49619e929a9,0xc9b194969259790e4906091a9ac8c196,0x1949491951b7949bc8c19579549799a3,0x349ef8c0e49549a9585c1949df8c4919,0x3b1b79cc8c49197979b84c5491949749,0x9c6ada95a9109c5a9009c5a96adff8c8,0x29dc8c649a92929009c53be9e9292920,0xd721d300dc84c19d0d4949194919e9,0x9509c49409c21d00d309c348c521d00d,0x929e9e90e29a9a988609c494c409ca94,0x38a49491949e84c19e929918c448c9b1,0xeb8aab000d00dd84c8a1919d0dd0d78a,0x4c909c19a9298a09c199b1949909c21d,0xa1e5b2e5a3be9291d8c619e9e90e2949,0x9c2d8c648cfa1b75b35a594c743c7e5,0x18c694c843c2e2931d88e09c7930b38c,0x8e2988d88119c1e29c09c3d8c1a988d3,0xd09c88d4d8c748c1a29a90b32988d39f,0x1d9e7c894c943c2ee95a88419ce97e97,0x1f8efb61d88719c1ee9c09c5d8c1ba96,0xa9d09c61d6d8c848c7ae93be97fb61d1,0x78a38a638c498a19d43c88a19ca9a09c,0xcc94c4be09cab08aae7c447c1e8aaa8a,0x3e19ca94cc43cb09c4919d19cb94cc19,0xb43c4bf09c3afa48c5547cd0dc43c79a,0x9c8a7a0c49029c19be7c747c2929f19c,0x63295e7c847ca16c29e43c0b32979a12,0x9a229c8a4919518ce9e929619c297d8c,0x329ca93be9e9019c8d8c27e99a9a7e93,0xca954929e9e92929809c429c29609c29,0xd88829ce949f29acd88529c3be9299d8,0x983bab4b119cb48c68ae38c947c59fbc,0x28cc48c56afa47ce9c29c29b29c809ca,0xe9b16cf29cacde29c29d29ca94b219cf,0x19c29cd8c62929d47cd16c0e29a29c29,0xc6e9e9e16ce9e929b16c039c49fe9a99,0xd19ca9a97e93296af8a4919e9319cdd8,0x9c20db9b9fae929ed8c5e9e90e29b19c,0xd685c2a4cf43c20d20db0d8bdb5a8813,0xd88439c20d20db0db0dc09cfd8c09161,0xdfab0d61d7ad1e20d1e8b20db0db0d61,0x43344459d09c61d0e8cd48c7ab0d1ab0,0xc10d10d59e1d111139ce09c404e414fa,0xf09ca0de48c5785c4053cfab93791053,0x797917979379fa79739c40b5910d239c,0xeb91b9379839c42b591339c791e8c493,0x2c11939c11b0d12982e1b9019c2e8c21,0x9c10d10d18939c1439c119cf48c641b8,0x1539c219c138c058c510db0dc39c29b3,0x639c295e8c6791181a39c1b0d1d39c11,0x269b0d319c6e8c6b911b0d181e39c111,0x9c419c890890f7c2e890989b98778989,0xb9049c7f39c09153cd1d269edd0e0913,0x269d1d239c519c62d158c5885c89153c,0x9ce97e8c4971f7c1e0977bb909149c89,0xc253c097bb909770909249c892690933,0x20d6be9e92eeb20d619c8e8c60e09985,0x9439c719c258c689091f1c0e09349ceb,0x8c5d1d20d649ce9549cd1d2a098349c0,0x9449c20d09749c0e09539c819c238c35,0xe90909849c0e09639ce9be8c61e6be90,0x96949c020d919cce8c61eeb20d0e6be9,0x106650091a9458c60b6118a96c976361,0x49c6091b19c928c0617d60b611655d09,0x49c56195091c19c06651605091566659,0x509525c77c16551565655549b77ce1da,0xe1dd19cc950e1d09515a95e1d2e50b65,0xc497949a71c1906925949bbd19555edd,0x19ab10d59d77c553c5a4df39c7949558,0x77ca26c10da85c3c4c1553c10d590692,0x6b49c566510d049c10de19c658ca0d5e,0x64950915de8c1914951963b49cb85c65,0x758cf77ce75c19069259c49c19496496,0x919519555656550ffd8b739cef8c248c,0x56566e929a95ee8c198109515a9b4d52,0x787c0918a96753c7636196a49c6687c6,0xc0910d887ce1dd49c6091a9fe8c60b61,0x6c10dc85c590953c6925910d19496953,0xd49c610d249c10d129ca0d858c987cd2,0x666091290f8c366a87c09129a53c3676,0x958c269069259e49c194962b98ad6565,0xb06109163b60b6166d1d2839c229c62d,0x9c914ba91b0b618a96059c6091f49c8,0xce90981a9a9a58cfb196129291ba91a9,0x9c9e4fc91b091829c55610915656059,0x16661a665a98beb929c0c9c9d87c159c,0x91b091a29cb58c66e87c0910916259c6,0xb8ba39c009c338cc58cdf8cf87c359ca,0xce71c3b2a15c4cffdc955657af197c6e,0xc156397c58bb39c109cd58c559c49297,0xc10d6c4c10d3b2aa95c4c10d1a50b159,0x565649c10db29ce58c659c10d497cf26,0xc29cf58c3b22a2ad1d12a0b2a0b8b509,0x3b2a1859ca9a4de7d759c5667af62aeb,0xc5611eb8bd39c209c959c068cbbd597c,0x8c66797c091a96a59c1661a6609158f8,0x94ba91b09c914ba9a9c9c9556091299f,0x6259c61a7c66b59c6e929a9c9fb1929c,0x10d3b2a110da9c59c0910da59c51a10d,0xc6849c10df29cd59c268c10d2a7c736c,0x59c609129bf8c663a7c09116660b6b59,0x9291ba91a96be9129a9a90b618a9a964,0x666e90981a9a9cf8c368c19614a7ce92,0xc468c2836c3b2a1f59ca9e59c2a1a6d5,0xd1dcb039c069]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := ((s13_d_7_0 ++ (s13_d_7_1 ++ s13_d_7_2)) ++ ((s13_d_7_3 ++ s13_d_7_4) ++ (s13_d_7_5 ++ s13_d_7_6)))
theorem s13_l_7 : LevelNA s13_T 7 s13_d_7 := (LevelNA_append (LevelNA_append s13_l_7_0 (LevelNA_append s13_l_7_1 s13_l_7_2)) (LevelNA_append (LevelNA_append s13_l_7_3 s13_l_7_4) (LevelNA_append s13_l_7_5 s13_l_7_6)))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 1679 = s13_d_7.length := by decide +kernel
def s13_d_8_0 : List (List Nat) := decSt W_tab 408 [0x29419c24bfe9,0x29419c24bfea,0x29419c24bf88,0x3f834bc7b5cbf62,0x27d9e94617b73,0x29419c803062,0x29419c24df42,0xa40a135d0cbf62,0x41c090daa7bbe2,0x41c090f2d85962,0x2927e9d6d962,0x41c091236c6162,0x41c13895ad9f62,0x29419c24bf9e,0x29419c24e3f6,0x29419c276e39,0x2941a033c43d,0x2927d18f843b,0x41c090da910437,0x337027010437,0x41c0916c4a6d56,0xa40a135d682eb3,0x29419c803ea3,0x19d37942f3,0x29419d2f71f3,0x41c0916c4a6d4e,0x29419c802eb6,0x41c0916c4a6d4f,0x3370b8ba6d4f,0x29419c24bf78,0x29419c24bf98,0x46aebb5b598bf5f,0x2c598ea7bfb73,0xa40a135d0cbf5f,0x66ed39537b87,0x41c090dad05fdf,0x41c090daa7bbdf,0x41c13895ad9f5f,0x29419c24bf96,0x29419c24df2e,0x29419c276971,0x2927d18f7f73,0x41c090da90ff6f,0x33702700ff6f,0x29419c24bfc2,0x3c70ae3f4b0bf5b,0x25ec5940cfb73,0xa40a135d0cbf5b,0x66ed39537b83,0x41c090daeedadb,0x2927d1cedfdb,0x41c090daa7bbdb,0x2927e9d6d95b,0x41c091236c615b,0x29cf8cac1f5b,0x29419c24bf9b,0x29419c24d8ce,0x29419c276311,0x2941a033b915,0x41c090da90f90f,0x33702700f90f,0x41c094be68f956,0xa40a135d0cbf56,0x66f39ccdbf56,0x66ed39537b7e,0x41c090daeedad6,0x41c090dad05fd6,0x41c090daa7bbd6,0x3751a7b143cbf56,0x41c090f2d85956,0x2927e9d6d956,0x41c091236c6156,0x33706fdc6156,0x41c13895ad9f56,0x29419c24bf7b,0x29419c24d0d6,0x41c090da90f119,0x29419c275b19,0x2941a033b11d,0x2927d18f711b,0x41c090da90f117,0x33702700f117,0xa40a135d0cfa43,0xa40a135d0ce723,0xa40a135d0ccda3,0x66f39ccdcda3,0x3755826b16b7b73,0xa40a135d0cf3e3,0x29419c24f3e3,0x76d63a190a37b73,0xa40a135d1bfb33,0x66ed2933eb33,0xa40a135d3a7633,0xa40a135d79f673,0x29419c91f673,0xa40a13c64aef73,0xa40a13a1dbe973,0x2941e0f3e973,0x66ed6df3d973,0x1a1784d973,0xa40a135d0cbf4e,0x66ed39537b76,0xa40a135d0cbf51,0x66ed39537d11,0x66ed39560755,0x66ed2924af53,0xa40a135d0cbf4f,0x66f39ccdbf4f,0xa40a135d0cbf60,0x29419c24bf60]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelNA s13_T 8 s13_d_8_0 := levelStepA_fast (nl := 1679) (nx := s13_x_7) (decHints s13_P 4433 [0xb1e31e08972d8e31e01e314d00069000,0x3d724e70077007764d000590008883d3,0x9691e059591e0833d7723d4771e07749,0x1e0895434d54843dd0d4989494497e06,0x1900aa1e05b01006d582d8984d474d49,0xa3d0aa0888826d00716d3845d1949490,0x968c9d68b3d094a10a60d61906005b01,0x9daa56d069620b6bb59603f1611846d1,0x900773300077338bf677d694d0985d1e,0x335981933866d773319191e0772e34e1,0xb1e31e089f9d8e31e019333a3d1e0593,0x823f19492ed1e0aa060005b010880ad3,0x9773375d4949049088883ed0078833f3,0xe1977332ed31919dbf4953f08b3d494,0x459593388801c02063f7319495ed4933,0x33319319374336ed03346d43d692b727,0xe38aed2493f7383f388ed786d333876d,0x3f5e323f41e3bed4333cb4b24d459591,0x1d3f050844d3381ad33ded4c3f43338b,0x6d319343fed033134d5451d93d593eed,0xd09ebf020b972d8f3f30fd38e3f33377,0xd7786d376d197eac7d0f9d770952b74a,0x20590f21c096d00190004f78d7d781f,0xf47b8ed994989494494e01b2e06ad069,0x900883fd897ad42fd4900190891fd4e3,0x96b43956d000ba0003a5e00cf0190001,0x45fd1b00190895ad4a5d47b9ed995ed8,0x71e33e19a4d0e19a4d1919881cf8924f,0x491919772e33ed8a77333cb5b74d491e,0xfa080c23d49e35938aad77335fd8a2fd,0x93080cd7d1e3a7d4080c4333cb5b84d4,0x3d83d88e72b788bad080c3324f47ad41,0xf1e74ed89f3d0ad8777cb5b82d8940df,0x681bbadf3d771cf893fd89197f3df3,0x1b0933d147d7dad318d194908d08cad5,0xd7b44da93b43fc91eda90b77d65b06d5,0x834fc988eadc90b1b1b4b14f0af04fa2,0xaff5dc91aa2d57dc90af28da2d54fa9,0x3f3be9a9290afc9a2d97d4ba995da97a,0xa6da2de7da99adc94fdfb197fda2d9b9,0x4f8d0d400d80bd000703019000b6d0af,0xa09fd21d00dd0dd0d0000d00dd0d5896,0xbd4aaa10a198bfdaa81bdaa0bd04a0aa,0x83cf4a30a0a196198b4daa68c5daa093,0x381b8fd77335bd08838d4a0aaaaadfd7,0x198a4f7733191988858d773e37e19773,0x7719198b4f33773333e194b64f337719,0x38e198c5d57733c6d5cf0519198c4f33,0xf57733c4d5191986cf773e32b7775933,0xd90392e0d4f7fb33996d1b019190997c,0xb39999939996cf89b4fd9994393bdfd0,0xf2e1b08bd0d90399968d1b0099997bd9,0x9171c99ba99efdd999993a993999994c,0xc089bdd99b39391e8b190d99b2e39999,0x966d7e932919195bbda961919a9a9a71,0x7cf5a909c4fe9a9129a98a4fa9bb9fda,0x1ea98e4fe929a9a99bde9e90e29a98a9,0xbe9e92929a995d3be9e92929a9a9e71c,0xd19a90e297aa9e61ce9a9a91aa9292e3,0xe08ffd1e019191e8e9e929291ea92b7b,0x1d1e0222402d22211ddbd222402dcbd7,0x1de4d5e06900019000805f2202d4ebd1,0x478d00d1e089545401d01dcb589d5d40,0xf60d10591012e05b00a0d6d5fbd8901d,0x2cd60de6d008988d81c89590e60d389c,0x91c0900f160d60d65906005b0100a088,0x6bb59660d1660d1160d60d1968acf685,0xf0960d1c91c0a35f06968991c2095c0c,0x5f0015d0100a0605b0aa0f91c645f6bc,0x8820f60ddcf00898810f5960d60d385,0x8a5f1830f0a95f160d1e4d015dcbd00a,0xd160f0a50f018b5f16cd592e160d60d1,0x92212d19377db020d5f107d1b8d15d60,0xf33392d7cd59395f12d333db0bbd5d6,0x7dbd19193388e5f0490d8d99d3392d87,0xe3897cd59388b55f1e388fcf088b9cf5,0x922ea46f0936f020772d88cd338816f2,0xd59a1d36b6cdea880df0b9a1df9d0956,0xc1c05900c0f99d4dfa1d882df99d89a1,0x43a50f1e03a5e00d1c0690203a00190f,0xf3900590892df43a43a3a3916f8970f,0x1b5e0591e066f05900885df893a4d,0x3df43a43a3a3926f89c8d43a35f000ba,0xbd8a8e3193888df893a47df390059089,0xf2e3bbdcf8a1b8a333ab6b78d8a792de,0x1b8988adf92d337df8ad0f8a59392db0,0x792d83d8999d8999d99d8999d0e89289,0xd40dbb20f890e40d92d0ad89ab6bfbd8,0xf92d8df895df89598940d40d92d8cd40,0x91a38edf0018fd1c50068cdf40d40dad,0x1ed45f66bd6d51b0905fa947d893e1c5,0xb3b6dfa8dc0f0e1a29eb07d15cdc911a,0xa8d11f1a1a298896fc98801fc9cdf1a1,0xc90e1a2997dc97aa8dd4d4ba92957dc9,0xdf29e0fc956feb591e1a29d8d1acba8d,0x5224821f5e05900019000ddfa8d1a1ab,0x4a0ccd522bcd4a6f21d1e0224522221d,0x242f1c42780f1c281d5b0695b021e010,0x66906005b0104a085f1c283f1c00693e,0xdd611f8d2196841f6831f8b217f1c60d,0x2c4ad6f06968ff1c226b6f225960dd1d,0xd04a06010aa0502c6402c681d261f120,0x1f0069237f227f4817f788e6f005b0f1,0x1d4a1dd0921f0f1dcbd04a0891f81d87,0xc0957f09612c81d09b1f09847f0917d8,0xdc12c4ac1f0690919d090967f0909812,0x1973311d0490e1f0977f0981d09d1ff1,0x11d29d692711d1dd7711d09bacd5902d,0x7771919777a7f702d711d8887f02d777,0x39d2e727727abe6f12db912d3e72e219,0x97788b7f0490884ddb91e73dd12d22b9,0xb8abf6f77788d22c086b0f1c53dbd191,0x22832c7732c788888f7f1e76927e7f4a,0x44218f2274f8d22259591e259591e237,0x2d402d2227f7f7702d2722bb17f402d,0x1e32c050393d8f1f02d42228f76dd422,0x9d77b57f451d51d88042c0155902d7dd,0x2f51d02d888848f02d402d6922fbbb3,0x7fea2a42c22b9ea7eab6f222c6f4e272,0x68f78ddea22b948f22275dd72276bcb2,0x590152c0190052c06900878f22d42cb9,0x222d9432c22245bc1f0026e0252c0200,0x8552c22452c4352cd9006902224542c,0xddba42ddd6f0003a0001b3e0694e0690,0xd900690898ddba458f46ddbad969d893,0xa311debd8a8e71978952cba899dd422f,0xd742c728f7db71f8a7779b8adb4ba6f8,0x2c77b52c11d22f8a352c8a2b7768f711,0x1d23d402d402db9402d44402d4eb48c5,0xcfa4ddb9db81f40efa11d4db4bbcd431,0x52c11d9dd4452c8694fad42cb911d732,0x62c78262c00098062c50068e52cfab9b,0xa402c64bccd5c9105fa933d69697a244,0x78f7ab2dbbf1fe9eb8b77f0991f1b097,0xe988862cc988a8fc97a0b1b2b552c7a8,0xc91ab2dd4d4b3be9f5dc90e7ab2db62c,0x7a7a38f7a7a59d7ae9a7f0e7ab2d9be9,0x31e07a7a98fb2d42fe932fc988fc969,0xd0d0000d00dd0d58921d4cb5c62c1e07,0x8f5b0100bd05b010aa0d62c21d00dd0d,0x8f008988d8f89add4372c4852fd0d88b,0xc48382c4888f72c8972f419fae08888e,0xc62c088a82c89982c48782c1e0898582,0x69f6f82c6509e82c1d82c0921f01e4d0,0x5cdd09bdd188392c06292c0b65616518,0xd07acd5901d19493300d049089f679f,0xd00d8b92c01d01d401dcb589bbeb19f0,0x21d06923d5d19497721d0208b2f01d00,0xf21d21d888a9f8973d21d54abeb72f2b,0xa2c075351919549191950490d2f73dd9,0xc55e9f5d0d390c895455b8f8fd6a2c55,0xdd0d06c8f721d300d19d0d588f9f58a2,0x2c21d00dd0d8ca2c8921d21d40ecb5d0,0xd224595901d01d88fa2c020343dd0dea,0x2cd0d8bdb82f73d401d882b2c0696973,0x3d8b2c01d01d8947b2c573da9f01d85b,0x8eb2c24300d24d4db2c2b01d8889b2c7,0xfb52f01d4480c2c400d4595901d401d4,0xd84c2c00de9f01d401d3c2c00d2c2cdb,0x1d4888c2c00d7c2c46c2c401d401d01,0xc5dc2c051d559595559595050358bc2c,0xfc2c5a90c55401d895cb5d0d5562fec2,0x901d45595901d5500d34d551d2c01d58,0xf401dcb5a90c444882d2c500d4a90c55,0x2c00d6d2c45d2c5401d01da90c500db9,0x69695020b95759d2ca90c01d48d2c57d,0xb2c458d0d55addeabd2c5ad2c0696952,0xe2c0190fd2c1e0573d588cd2c558958,0x2c589c2f46b392c6e01e2c0069020590,0xc894e2c482e2c1e089545d2c54bbbbca,0x9c9f4c92cba0003a0001bde06e2c55e2,0x7e2c1e089cd2c45bfc2c4bbbb3b8a2c8,0xdfe2c08de2c491901988ae2c899e2c48,0xd300d1919d0d74d498a0f2c589d0d4d0,0xdd0df9fd0d8d0d00dbb782cd0d8a721,0xd82f2c19d0d1f2c21d00d3b2e2c00d0,0xa300d78d8a5f2cd0d8d0d00dd0d4f2cd,0xdbbbb2cbbebe8f21d8aeb8a721da6f8,0xe2c8a3e2cab0d0d21ddd2c00d5b0d2c0,0xd401d44401d4eb4887f2c21d6f2c00d8,0xd4fa990cbcd4300d84d401d01d401d01,0xced2c00daa2c00dbbbbebf8f990c400,0x988af2c990c6f2c00d9e2c44e2c40499,0xd82d8973d8973d73d8973d0e892891b8,0xbbbeba72cf2d8921d8940df2dfbd8721,0xc895e2c89089f2d6b1d2c21dba2c21d4,0x3c5005ff2c5581baf2cf2d7f2c21dae2,0xa2c579f509f09515a955203c5103c500,0xc98303c50b1bbbbe2c5edd5e1d5bc2ce,0x9d62c06d55903c58703c50b403c5503c,0xdc9e1dc99fdc97aeddccd51ae1dd6d5a,0xc96e2c505e1ddbdb2ceddd2fe1d99fed,0xf1dd60d0a0ef2ceddcf2ce1d6b3bce2c,0x490a160d3638c03c496b03c091afeb19,0x213c60d0a0a113c788e03c5960d60d19,0x26513c11afeb72f17d81de6f95f4a088,0x692913c238713c1949ab0981d76722af,0x7f30f1bdb4d08c13c81db13c4a4aa13c,0xc1961949e13c6aa109513c1b03c5b8f4,0x8888623c788323c4a223c3123c0a8f13,0x3c4abbf6f0a9b55fafdaa2ede23c0888,0xaf19aa133caa4ac90c4b0a4a033c0af2,0xd33caa888933c4a8733c0a8533c0a883,0x3c6aa64af606c8f09188f33c4ae33c0a,0x543c666097443c60b68311195af6aae1,0x2cb1fa5fbfdb4d0666091aa643c19196,0xaa6133c168743c133c092af1c03cebf7,0xc1949888888f43c4a88c43c7988943c6,0x53c072c4a07f79ab65f2bdaa49c6d653,0x949543cc9d1949694a2495979d03c497,0x53c79a53c798853c5afaa49aa49d90c7,0x163c4a063c79f53c49e53c498c53c4ab,0x3c60b68311943c6aa3af6aa629f09188,0x63ccbdca0666091aa663c6563c609746,0x3caa1afdb82f81d612c81d17f60d60d7,0xc63c68a63c3853c333c81d713c60d886,0x73c59bb5960d09091f63c6e63c2d63c2,0x3f8573c81d60d88273c5b1692173c210,0xaa73cdbfb52f60d160d60d88773c0a2,0x1c73c31db6af1433cf13c60d160db73c,0x960d59160d160d11183c18f73c28d73c,0x4d50883c1783c160d188483c0a8283c5,0x6111a63c3a53c023c1b03c562f57f11e,0x160d1011d83c118b83c1a83c1983c591,0xcd63c11b43c533c11c03c1382c812c11,0x3c118093c1f83c1e83c60d6161611f73,0x79da02c60d160d60d15960d0a9bf1129,0xc0a813c60d160d191d03c393c1fb372c,0x110e60d15915b1083c28493c1633c123,0x79d60d1a93c1993c0a8793c1693c60d1,0xc5add67f0927f0921f506cdc93c1b93c,0x67bb9693c073c1a63c7b53c223c09513,0x937f0981d5b0b5f1e0988d93c6928b2,0x9c43c733c09913c092af09582c0919d,0xa3c81d60b60b67bb9e83c1173c1d63c,0xd8f81d22281d2692b910f4a33f1e0988,0x225922209323c81d22219222b9e03c09,0x3c4a83a3c81d22281d2692b9983c81d2,0x37f1bb75f3cfabf7a3c8b1e26a3cb95a,0x6833c423c098a3c1f03cabeb672c09cb,0x991d6f83c1611f73c9a3c463c68d43c,0xbbf1b3c60b3c6fa3c09ea3c1888aa3c6,0x3c291d013c3b3c772c2b3c291dccfcfd,0x3cff1c291da83c91d083c2443c523c4b,0xc0fb3c0eb3c0888ab3c29b3c91d8885b,0x33c00042d0f0d0dfd01e2c0c3c1e00c3,0x881c3c899b5b3a3c4793c283c99c53c9,0x8af0bbc3c008bc3c089c3c087c3c0888,0x997bcb7baba33c623c42da13cf0d113c,0xdd93c3af0d6b093cf0db83cf0dfb273c,0xd3cf0d8ec3c60d0ba42d9b5b2b0a3c42,0xd3c6aaaa09aa1aa6d3c088881d3c42d0,0xb0abb782c4a0aaa3ed8d3c64919aa197,0xa19aa19cb153c49aad33c823caaaa4a4,0xbd3caa89d3c4a0aec3c79bca3c4a30a0,0xf0abbdcf8ed3c19aa8cd3caa4a4b0aaa,0xb193c0ac83c0afb373cbbebe8f4adb71,0x1c3c60daa74a9b6b2b1a3c4ae93c30a6,0xd160d160d60d188881e3c4a0e3c0acb,0xbebf8f27ddb81f0aa7d60d15911160d6,0xa3c1f93c31cb253c1e33c923c0ab13cb,0xe3c27d0e3c0acb2c3c60d1fa19b6b2b2,0x81d81d0981d0981d81d098e3c17e3c16,0xba72c52dbb20f4a4ed2096981d690e09,0xd83c709cb353c09f33ca23c4a213cbbe,0x2d1e3c4acb3c3c60d0940d097b293c09,0xb616aa68be3c50ae3c099e3c096e3c5,0xb60b616116263c6b23c79f509f091006,0x168fe3c68de3c066091eb2d3c6bb3c60,0x313c09db91f1bb5cd38d43f01f3c60b6,0x1a6c93c11783c573ca96db7af09c13c1,0x7e3c18b4bdb4c3c60d67a6ab7b7a3c09,0x681d0b6616aa68be3c62f3c69e3c09,0x4d3c61b3c60b6116553c043c6b82c091,0x65917f3c61985f3c6ff2c83f3c6091eb,0x9d1bb85f48dcbf09f3c669698f3c8b2,0x143cc23c09d13c1413c6bbebc72c09db,0x3c19b3beb5c3c60d660b611883c673c6,0x2f3c6ae3c098e]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := decSt W_tab 408 [0x29419c25353b,0x29419c253073,0x41c13895adda43,0x41c090daeedace,0x29419c24fa46,0x2927d1ed5ad3,0x41c090daeedacf,0x3370275edacf,0x29419c25452b,0x2927e9d70123,0x41c091236c8923,0x41c090dad05fce,0x29419c24e726,0x2941a0731fd5,0x41c090dad05fcf,0x337027405fcf,0x41c090daa7bc08,0x41c0914ff421a3,0x29419c6e66f3,0x41c090daa82cf3,0x41c090daa841ab,0x22b5be8d58b63,0x41c090f2d867a3,0x2927e9d6e7a3,0x41c091236c6fa3,0x33706fdc6fa3,0x41c13895adada3,0x41c090daa7bbce,0x29419c24cda6,0x41c090daa7bbed,0x29419c24bf6d,0x29419c3e25d1,0x2941a04a7bd5,0x2927d1a63bd3,0x41c090daa7bbcf,0x33702717bbcf,0x29419c24c021,0x3751a7b143cbf4e,0x22b5be8d57b76,0x3751a7b143cbf4f,0x22b624c4fbf4f,0x41c14bf0b80b33,0x29421187f173,0x2941ed18f503,0x19e31746db,0x29419ca64873,0x23dbc1fbf5ffb33,0x167fd9168fb73,0x29cf8cbb5b33,0x41c090f2d8594e,0x29419c33fb36,0x29419c33fcd1,0x29419c24bf57,0x41c090f2d8594f,0x33703f48594f,0x2927e9d6d978,0x29e2e7b68b33,0x2927e9d74f3b,0x1a23a9e503,0x2927ea586273,0x167fd81496b33,0x2927e9d6d94e,0x19d2c4eb36,0x19d2c4ecd1,0x2927e9d6d957,0x19d2b5af57,0x2927e9d6d94f,0x69410d94f,0x41c091236c6198,0x41c1995cc34633,0x2942421bf973,0x41c091236cd273,0x41c09123edea73,0x41c13895db5633,0x41c091236c614e,0x29419c527636,0x29419c5277d1,0x41c091236c618a,0x29419c24bf8a,0x29281a6ae153,0x41c091236c614f,0x33706fdc614f,0x438519bde66f73,0x2a5d8d624b73,0x41c13895ad9f4e,0x29420562ef76,0x29420562f111,0x294205657b55,0x29419c24bfc3,0x41c13895ad9f4f,0x3417e21d9f4f,0x41c090da90e470,0x29419c24bf68,0x41c090da90e460,0x29419c24bf58,0x41c090da90e479,0x29419c24bf71,0x41c090da90e469,0x29419c24bf61,0x15db53bf77b73,0x41c090da90e459,0x29419c274e59,0x2941a033a45d,0x2927d18f645b,0x41c090da90e457,0x33702700e457]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelNA s13_T 8 s13_d_8_1 := levelStepA_fast (nl := 1679) (nx := s13_x_7) (decHints s13_P 4452 [0xf77ae3bf3c2221afa2f7271e3af3c202,0x52bf29d1e38004c0498aaf771e32289a,0x1e3404c498caf2bf59e3692bf249b03c,0x224987f704cacdb1d72d604c5504c2bf,0xb1d804c77a1d59a1d197770952b73093,0xc593a1949330c04c498a04c7904ca1d7,0xc92cd92dd3a3a991e3903908e04c7d04,0x398014c3a39393a43a39caf899af113c,0xdf3c398414cd9314c3a3a9939039214c,0x4c2e3a993999390e3a3939304c39ba39,0xb77788614cd93a3a39993939593ad980,0x4c5a213cb2f40d40d775a5a83d1b6e72,0xd775a5a4b014c59740d40d2e75a5a50,0x14c591a1949335d14c496888914c40d4,0xa29629604c52909aaf313c99f2947d7e,0x84b914c1a2929714ce9a04c0e1aa9811,0x90e2957d29e9224c1a1aa90e29124c29,0x91e1aa9290e1a7a29baf29e9a7f1a1aa,0x324c202a14ce91a1a29a929295b114c5,0x4c77795724e759222513c5727797cd77,0x333222337727724c577624c797722842,0xe31933772759591e359819333713ca9f,0x5de3d93d8a24c332233778824c333223,0x369233319315593717252b9f39dc24cd,0x1949770228f24c51d3e24c3e3dd24c33,0x39c8dfb1ed90d908234c6969ba23134c,0xc89bad9424c49afa13cc9fba3ddba12d,0x4cfbd90d9634cd9534cba434cd9d9824,0x9d9524cd93a39df3cd98834c0eba3973,0x90eba39d24cba924cbafbd90eba9939d,0x6e3593338b34cbabaa34c39d9fbd97b6,0x24c79b13cd9ffa4ddb93331d31d23d79,0xb93331d794b434c6b3fab92e331d31d6,0xe933d6923144c1949775226888d34cfa,0xe9097ae96e9724c5e91aafc13cd2f49d,0x244c7ad34ce9e9b34c7a7a293ba24c3b,0xee9f5de97a7a29544c3b0ee9444ce98,0xc1e7aa9291a29bafe97a59d7a29d8d3b,0xa7ae34c29e93be9e95b534c697a7ab24,0x49d23c74f744c49644c7749493349db7,0x4c5944c794949844c495795497989494,0x4c0aa44ce23c5d7f80f5bd49744c4964,0x788e44c38c44caa0a0c195bd19494ab4,0xfcfaa853f88888888154c8743ce23c19,0xa19aa75d653cb4d85a2c4a0bd22c0a0b,0xf54c28d54c590a8b54caaa54caa4a4b0,0x364c0a264c0a8064c60db4d195cf694a,0xc4988a64c4a964c0a88664caa8464c4a,0xe64c2e32bf49333749f23c3a44c49d64,0x9033ce7f7b44c49074c495f64c334949,0x33c44c5577974949174c5793e7794934,0xdaf1919770e192e377330e19e13c6577,0xbfdbd3064c43d1919574c57733faf58,0x2b7270b59593388774c2249333c7f7f3,0x8c74c7b74c1e3a74c51e373319319369,0x338084c333eb154c24d79f74c73e74c3,0xc4e359591e38284c879433cf13ce9f3,0x38984c33884c798684c1e38484c3339c,0x3359819333023c5d84c53264c58b84c3,0x35e84ce3d53337533319319351d55959,0xe3d08f338094c5333254c34d55f84c35,0x4c333e3d53e31933e3d5593335981933,0xc57364c5694ce3d33594c533494c5829,0x1977692b77696919777b95223c5dd794,0x9a94c575994c75894c775b74c3577197,0xa4c3f94c19e94c49d94c0c94c0b94c4,0x5ed564c354c464c0844c082a4c51a4c7,0x3c623c933c8a2cd969d3926f4cf9958d,0x84a4cab684cdaf996a0c89424c4cafa3,0x880b4cd9fa4c39ea4c998ca4c0888888,0x6a0c9939bad9524c174c3a39304ce64c,0xe2fd9894c393be84c399b7beaf0efbd9,0x4c0e498883bfd97b4c391bf9984b4c19,0x949b33c84f454c491919497db4c379cb,0x90fb4c5eb4c79494b4c57954979e9497,0x5694924c4c59493c4c7981c4c490c4c4,0x9c33c723c5e9632c79a0f94fa94919a9,0x9494c5799b7bfafa9a949a9497a0c794,0x7c4ce96c4c795c4c49fb4a4c1949e957,0x4c2e1931919ac4c19199c4c19198c4c5,0x71e3d33c823cf9f7733fb554c74d49ac,0x8bc4c77335c4c49fb5a4c1919773e31e,0xc31d732c333964c754c84d798e359333,0x31d994c2e3fa31d624c79e33c923caa2,0x6e72b777884bfcb336c4c79fb6a4c193,0xca23cba2c5a8cd777a64c854c82d944c,0x4c1975a5bf84c3e740d5a504cf64cf33,0xcb4c495191955881b4bf1b777b4bfb7a,0x9109515b23c5a4fb64c574d4c33d4c19,0x53b0b1bbc4c59b4ce95295b84c574c5a,0x6d55bd4c589d4c19587d4c19a956d4c,0x604c5e9832c299cd6bda963fc64c954c,0x9bbf74c3be99a0ca9297ae9724c51a29,0x4ce96bf29cc4ca98c4c5ab4c8a4c1952,0x773330e19543c0002b777593331e191d,0x98cd4c773319191e0772e33e194af007,0x98b191900e4c99fd4c6ed4c7fb339199,0x3939daf1e1b01b0643cda2cd99b39399,0x82e4cd99b39390e991e4c9b3999896b4,0xd9d93a9939992e39eaf3e1b0994e4c99,0x99985e4cd99b3939998b1999bafbd9fb,0x96cd4c6ea2cf2f6676361919567e4c69,0x8e4c66091a95e4c60b60b61611574c5a,0xdd4ca96be91290ea99e4c60b6180ea96,0x4c1967a6e9091a681129291ba91a9a96,0xe0d222e0de0d222a96e90981a9a93b1e,0x69ce4c270d23be4ce0dae4c270d23b2c,0x3cde4c6969e0d59592e0d2e0d59e0dfb,0xd70d6ed1f4c20f4ce0d28ee4c06f2e6,0x82f4ce0de0d763c0b2b2ce0d218f20ee,0x21ee0d259e0d69e0d70d0bf70d21970d,0xd87f4c06f2f63c884f4c69e0d5959e0d,0xe4c2228cf4c06f28af4ce0de0d9f4c70,0x4c7727ce3ef4c222863c5b2c77272e3a,0x9963c6b2c771919338105c771e3228ff,0x6d8505c771919338305c772e192e3191,0x19219222a63c5222b9a1d705c202b1d7,0x1d8805c51d22a1db95222b1d522b9a1d,0xcbc0c213dce4c2b05c522a1d822a05cb,0xd05cbc0c213def4c290d2e63cc05cb63,0xb16959259122259bbfb690913d212223,0xb2c8b2113d90d7ed8015c213d28e05c5,0x315c6a74c8b2113df63c60215cc63c67,0x3d5926515c225965b1613d1113d21968,0x915c6bc0c213d1815c90d8615c696591,0xc8b2cb15c222a1db9a1d222786da15c6,0xc222592592227b74c372277a1d272073,0x822e15c78c15ca1db9a1d59259222515,0x5c3a425c0325c022225c388f15c22a1d,0xf4c04b0399ed8725c6969422625c5952,0x9af273cab2c0eba6ddba41e3a8bee4c7,0xac15c3a894cb805cba824c3a2bff4c99,0xaf25c3a08d25cf9398b25cba3a8925cb,0x2b005c9939df3cf98135cbaba035cba3,0x3a7b3b905cf939c74cbaba924cba0e3a,0x3a3a435cf9335c39593ababad15cba3e,0xe4cebd9a6e38735c33193338535cbaba,0xe37b3ba05c9a373cbb2c7728f73338bf,0x8a35c7733935c9a8b925c59377e15c73,0xa83f22e35c2592269221928c35c1e202,0x2240db940d473ccb2cfa22240db940d5,0xc592fa22240db940d2fa2225ae74cfa2,0x5c522638888f35c22fab9935c5a8ba25,0xf1acf4c05f69697a22159645c1a09844,0xc7aa24c1a2b105ca9aaf573cdb2c7af1,0x7a1a091a1a091915c63bb05c52a29f74,0x2a2988745c7a1a3b3b535c7a17a8f15c,0xd2a2993f7a7ae45c7a1ad45c1a88a45c,0x5ca929baf2a7a7a38f7a0e1aab1f4cd4,0x299bb25c591e1a7a7ab24c7a0e1a2b20,0x48f45c1e2331e27a7a1a1a045c2ab35c,0x4c02d402d1e28773c402d442155c211d,0x422355c11d255c42202d402d22211d08,0x3c80c2c1ee0d2155c270dbed8455c02d,0x270d184c370d8755c0ee0d655c70d297,0x3c88a55c0ee0d59e0d59e0d69e0d955c,0x888165ce0de0d065c2f55c70d8d55c18,0xe3665c222a73c2c2c33322233565c222,0x2e3655c28965c332233228765c333225,0x65c1e3e65c28c65c5e3b65c2b73c3c2c,0x3c4c2ca1db9a1d222175c222b1db3f8f,0x275c22b1d484ca1db9a1d222323222c7,0x8675ca1d81e2575cb1d8375ca1db9a1d,0x8875cd73c15c2c13d113d955c290dced,0x318a75c1584c13d113db65c90d2183c1,0xd8c75c5913d5915b113d113d1275c22,0x485c3488185c1085c113d1f75c2e75c9,0xd4a85c48885ceb4785c3a685c4585c42,0x8283c7c2c40e3a43a489b255c43939de,0x3a43a7b375c39684c3a43ac65c39765c,0x3a395c3a8195c3988e85c3a488b85c39,0xa7b475c39784c0e3ad65c39865c8495c,0x2e3b95c1e38995c3a3a88695c39591e3,0xb85c591e37b575c483c8c2c333ab355c,0x969223281a5c1e20a5c28e95c3384b9b,0x9c2c40db940d065c2225a1ad223a5c26,0xc2225a984c40db940de65c25a222583c,0x4a5c40db9c95c5a9bc85c40db940df75,0x2c0e40d5a2ad29a5c69fafa287a5c288,0xa9bd85c5920e40d5aa84c0e40d683cac,0x8329fa5c188ca5c18aa5c40d40dd95c5,0xadb455c2944d5913b5c1a2b5c180b5c2,0x84c1a11af65c29965c783c18bc2c1a11,0x5c299be85c0e1a11a1085c18675c818b,0xad1a9b5c1a87b5c29884b5c1a14b4be9,0x85c591e1a075c29a65c0e1adb555c293,0xbb5c5ab5c51d5351a1a4b4bf95c299bf,0xb5c5eb5c01d58cb5c55401d8955cb555,0x4c30c5c1fb5c4d2c52d2c142c1bb5c5a,0x1184c5c159591182c5c1e159111c5c09,0xdc2c290c0b042c160d60d0afed16c5c1,0x12bd84c0ac24c19187c5c160d1ec2c4b,0xd15b1bc5c289c5c11160d60d59160d1,0x5c160d1fc5c0a8dc5c1cc5c60d159596,0xe351d55fb5c53d5c52d5c11d5c290c0d,0xc1c5c56d5c555d5c35354d5c3332bf52,0x87d5c55b9a1d51d51d55b1d535355342,0x922553575548f9d5c5cc5c5551da1d55,0x8ad5c551d5b9a1d595595696952fb695,0x5c593a010ed5c5dd5c3cd5c551d5a1d5,0xb4c5cdc5c0cb5c039a5d0e5c14551dfd,0xc294c99cafb83c5bfc2c4e8d58f3a3a8,0x886e5c39883e5c3a81e5c3a43a89805,0xa3a9939304c4d5c88ae5ce8d9e5c3a3a,0x3e3abae8d905c7d5c393be84c39d24c3,0x3880f5cbb3a3a88de5c39593ae8dad5c,0xd2ce3d742c338b5c5c78ddb5c6e31933,0x593e3dbd5c3e37e3da05c8d5cc83c5b0,0x518f5c153151885f5ce3d3384bab1e5c,0xc50159f5c13bee5c5111551551559595,0x90fd591a5695211acf5c1195bf5c1af5,0x594c529e24c11a18d2c50c0c842c11a2,0x1a14f5c29bb2e5c595151a1a1511a1a1,0x5af3f2e51d251d692e51d1a5df5c0c0c,0xd5cd83c6b1d2c40d40d9b6c5cfbdeb5c,0x5951d0e40d5a5bf84c40d40d75a504c5,0x531518ef5c40d40d2b2b5f5c5abb3e5c,0xc151a511151515151551598f5c155959,0x6c1591a55106c15006c1ef5c153b1f5,0xc51c0c02f11a2d5c1d6d529b7d515952,0xc59511a1a7a1b05c529f24c11aa91604,0x53e21dfff5c1c0c1a11a57f5c29cb4e5,0x6c09698b269222b9406c28b27306c8b2,0xc8b2a42c232d0b0df4ac7d098b228850,0xc209794c19098806c8b24a704c098ad2,0x909c6f2b3c22099d5c59098a06c09b15,0x2f06c32de06c4a8c06c60d0969098b26,0x5b022416cb9316c78116c09016c0981d,0x6cc06c04b004d3dfd95ad0956969ba20,0x4805c99424cd93ccd2cba8ddbaea6b50,0xf904da16cd98816cba88516cba89c15c,0xafbd9524cf9d9804c8d16c0eba08b16c,0xad5cbad15cba3a04d905cf9d9894cbab,0xbaba126cf9026c04df16c7b691eba04d,0xf76b606ca6f9ab1db0f3e7192e78226c,0xdbd5c7e15c73b1da05c9ae93cdd2c768,0x626c77526c9a426cb1d8b516c2b1e7b1,0xa1db9a1db9b9a1d2b59b9a1db9a1db98,0x93ced2cfad42cb96b706cbcdb9b1dd7d,0x6c69b90efab1d994cfab93b1d624cb9f,0xc222028926cfab9826cb9426cb1d8b61,0x222b94dfe9fbf692e2592c26c2192b26,0x716c6927a222b9522209522b9904c095,0x96955097095098b522826cb9526ce98b,0x9095f15c1509509509578f095692256,0x6c09698b55095095090951b2b226c8b5,0x912f7a116c09ccd589dc0fe904f695d2,0xc7a1a09b05c5097aa909724c5e9a04c0,0x98b5a26c89d726ce99b816c69509025,0x26c000e26ca94c89034c4b04c1b099fb,0xcd94c6c3c0d903901b1e0136c0036c0f,0xd92495979c04c491999998888236c285,0xb3c0d907966f0991b008736cb94c4969,0x9cd5c79385c125c99e94c4999497949d,0x36cd9a36c79936c4968d01949d9216c7,0x36c1e0f26c4dd5c4225c4b04c3a0488b,0x685c425c47c3c0d2d040003900f36c0e,0x2446cdb4c04c346c593a48146c4046c4,0xd2d03a400390cf0646c4ed5c546c694,0x85c525c3a3a39f94c39134c43a8beb3c,0x6cd2d3a4746c393a0eb4d2d316c43a47,0xc0036c89416c4225c89034cba0898884,0x625c9c3c08900025d0d900b46c1e0e36,0x6c22259222192226922e46c898c46c89,0x90a4c22b9d04c9bfb3c02200b90d90f4,0x22156cb9056cd9ba069222b9fd5c222d,0xc89416c4dd5c99a94c456c0bc3c8256c,0x3c00062d0a0d08bd2e0b46c0f36c0136,0xb94c560dab0c3c8888556c885c1a4cbc,0xa0d0d4f06962d2559a0ded5c519a56c,0x4c2a4c562d234ca0de04cab0c3c0062d,0xcdc3c0ff2c562d5a0d5a0d985c725ced,0xc4f04cce0f56c5e56c62dd56ca0d8b56,0x4a85c825c190166c0066c063a4c89334,0x6c48366c00690206bb590266c060e5c1,0xc1b001b0049198b1900766c6666c8956,0x99936c49336c966c998999499866c236,0xb39390e995fd998a6bb56c7fb3391919,0xc9b3939995a4cfbd99939ec3c7e2cd99,0xcfbd99939998b66c99992fd8a1999a66,0x66c8a4b656c7d92bc46c3395b046cd66,0xccb1c3c8e2c8ad9d922f8a39397df8a4,0xd9e66c390fbd9516c391e5c39b85c925,0x36c3a43a3a43a43a43a43a4eb488f66c,0x93924f4566c44b756cfa42bd46c344b4,0x6a4c39434ccb2c3c9e2c4c0dc0d9dd43,0x891b8988276cc0de66c3904c0d616c39,0x7894b536cba89baba89ba89ba89ba892,0xd9d91cf89666c894b856c40d895b146c,0xa4cd9014ccb3c3cae2c8950d50d8df89,0x3c681b276c50df66cd908950d3e5cd97,0x6c998a76c556c976c00876c005776c5c,0xc5956c09256c1946ca9c36c89d76c4c7,0xe2cc9da952c6a9df9bd8ad766c6c9f56,0xa816c6a4e5ce85c1e4c8a4c8cb4c3c8b,0x88888f76cc96e2cc92f3c7b0b1b076cd,0xe46c1ac96b246ca9c95b636cda586c6a,0xda32fc96a6ae0fc92b7bd9adc9cbc93b,0x66c0686c6af85cb25cda534c6a114cda,0x676cda476c6a5ba]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_2 : List (List Nat) := decSt W_tab 408 [0x29419c24c430,0x29419e982176,0x29419c24c420,0x29419c24c439,0x29419c24c429,0x15db53bf77b76,0x29419c24bf4e,0x29419c24c419,0x19e2e481d9,0x19e2e70c1d,0x19d2b5b41b,0x29419c24c417,0x20465ec417,0x29419c25254b,0x2690de97e7b73,0x41c090da90e91f,0x33702700e91f,0x29419cc9d991,0x2690de97e7d11,0x19e2e99b25,0x19d2b84323,0x29419c27531f,0x204661531f,0x19d6c49f83,0x2941a033af7f,0x204a6daf7f,0x2927d18f6c4f,0x67bc96c4f,0x41c090da90e605,0x29419c24bf65,0x41c090dac1224f,0x29419c24dd93,0x41c090da90e609,0x29419c24bf69,0x41c09242d83b4f,0x41c090da90e5f9,0x29419c24bf59,0x41c090da90e621,0x29419c24bf81,0x33702700e605,0x33702731224f,0x33702700e609,0x33718f483b4f,0x33702700e5f9,0x33702700e621,0x29419c24bf4f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_2 : LevelNA s13_T 8 s13_d_8_2 := levelStepA_fast (nl := 1679) (nx := s13_x_7) (decHints s13_P 1881 [0xaa4c986cbad9634c886c3a39214c786c,0xbd999390f86c0e86c08c86c1b008a86c,0x6cd9916c395e5c39095cc25c998ca4cf,0x88396cd9296c39196c9996d0866c09,0x8696c1e0d90003909999899941b3e01b,0x6cab8939400998b190896b4394393900,0xc47e5cc96cba4d25cb96c994214c8889,0x4c43a0a6c0f96c0e96c3a0008c86cd96,0x2da16c43a4395cf25c3a3a39ea4c3973,0x9634cf9882a6cd2d3a41a6c393a03a4d,0x6c0e86c5a6c89b16cf93a89d25c1b998,0xd9fa4c89bad9314c7a6c06a6cba000e9,0xd8a6cd920ba8989ba25d9e5c89035cba,0x5cea6c99da6caa4c88aa6cba899a6c25,0x6c0f96c0f86cba62db16cfa6c3aa0d7e,0x2e4c80b4c62d834ca0d414c0b6c0006a,0x76c1b6c62dd16ca0dae5ca0d495c135c,0x6c000885b6c62d4b6ca0d82b6c1e2c0a,0x4c2b4c89934c4514c0b6c0007a6c000a,0x6c048be5c4595c235c009b6c08b6c03e,0x6c89eb6c48cb6c1e0bb6c089e16c00ab,0x2e01e2c0690205903a019096d00088fb,0xa99e2f89ba43a456c000ba0003a0001b,0x3c6c686cba893a42c6c9989ba43a43a3,0x9196c994c6c0e99ba0e993a0e1b00e99,0xf0efbd90e9939998b2b6cd99b3939999,0x985c6cd99b393919fbd99b2e3999991b,0xcd98a6c391a6c8c6cfbd99939997c6c9,0xc3afbd9f16c39de5c39695c335c8b3b6,0xa6c39296c6e3a88ac6cd99c6c39192c6,0xe3ac0d026c397b4c39a34c8b4b6cc0d9,0x2a6cd9396c6eba88dc6cc0d9c6c39590,0xa3aba50d0f5cd93bfd9614c8b5b6c50d,0xd6c03d6c5d3c881bdc6c50dac6c7b69b,0xa9b2b496cbada89d6c3a6a87d6c99884,0x89b4cdab34c6a714c87b86b6cdaaa6c6,0xada8226c6a6a81f5c6a995c535c85e4c,0xa88889b0d6cdaec6c6a4b5c6c1a686cd,0x34c6a814cdaba6c6a9b2b596cda0e6c6,0xa4b6c6c1a3c6c3a1e6c6aa95c635cdac,0xd3cfe2c773331919a4d191d6cdafc6c6,0xe198d3c4982e6c2b7775933319a4d196,0x733191996d49866c236c772e3199c4c2,0x3c4906e6c7d3c60f2c7733191984e6c7,0x966c2b2e7596e3ac4c1e19ac4c2e198d,0x6c49519196f2f497e6c6773319194c6c,0x1a94e6ca97e93291919a9ce6c498888e,0x9299d3c1f2ca9aad7e6c8a9a95a91ba9,0xe9295c6ce9e90e290ea98bc4ca93be9a,0xbe9e92929a9a9fe6ca98de6c8c4c0e3b,0x2929a9a9e7da97a0ea91a0ea95e6c0e3,0x6ca66c19a90e29a93be90ea9293be9e9,0xe71e3bd3c4f2c773337e19e9e929296c,0x936c498b66c1919772e3fd3c4980f6c1,0x984f6c8cd3c5f2c77336e1982f6c7733,0x86f6c77338c6cd66c19193e77e3fd3c4,0x331d426c0e3c6f2c31db52cce3ce6c49,0x2c5aadfce7888f6c31d9c6ce66c59319,0x8f6c5aac6cf66c2b71975a5f5c1e3c7f,0x8407c32988888ef6c5c4cdf6c19a981b,0xc29f0f86f6ca93be9a929a92f6ca97e9,0x92987bf29e95ca35c82e3c88f2ce9c52,0x6ce99f6c29bc6c076c1a3be9e98626c2,0x9a929a93f6c3be9a07c29888607ca9bf,0xc1a9b19b07c29f95cb35ce942f29bdfe,0xd3efa40dfafacf6ce9af6c29cc6c176,0x76c69fa59fa5a4bf6e3caf2c5abad3e4,0x7c188e07c11a15918c07c8f6c5adc6c2,0x1a11a11a1a11a11a1fab0d217c832911,0x85bf29d34c7e3c18bf2cb0de52c29f7d,0xcb0d9f6c29ec6c376c1a1b0d18926c81,0xf29a6d4e1ab0d617c2988317c1a1ac07,0xf6c29fc6c476c1a1a591a29e34cb0d98,0x7e9a17c0988717c8b2096909d07cb0da,0x9fb097afb09fb09fb0940d20db17c09,0x4ce9914c9e3c098df2c20dcdfe954dfb,0xce90d6c576c1aeb20d098ef5ce90980d,0xe7a20df17ce988c17c7a7ac07c20dbf6,0x6c676c1a7a697ae9a14c20dddfe9b6d4,0x7c660b616027ca966d07c20dcf6ce91d,0xd4c6503c51b09189646427c68227c512,0x5900019191e0091ef6c876c660b61165,0x45c62d4c89f34c4b14c9e060d0069000,0x9e07c4ff6c9e6c1e060b6006c14ca5c1,0x3c55727c5627c50b8227c51f3c6717c8,0xe4c5b27c555a27c5927c5827cee3c5de,0xfa71c08d7bdb007c5976cab5bb5da5c8,0x7c1958c27c8be3c403c5d1d262c10ded,0xd044c10dc14c0403c56952037c5958e2,0x6c556cab5bb510dea5c245cfb6d4c5d1,0x3c5917cd1d017c10d107cae6c1e2c5a7,0x6796237ca95527c8a9660b616137c630,0xbe6c4d6c660b61168d4c57d4c6603c0b,0x9a96698b2495979d14c498337c049091,0x9497949fe3c6003c09362c79fdfa9491,0x94960b6106c179fa5c345ca96cb4c490,0x9e4c6a17c09117c79ce6c495d6cb76c1,0x510f3c55537ca97e9329237ca955427c,0x5a96d6ce9529529637c555e9529a95a9,0x296627c61a660b6837ca966737c6e929,0xb6206c512b5c09169d4c6703c0b61a15,0xb37c29d14c68937c06091207c7d6c660,0x3c09462c11a2918d591a6698b261919,0x3b5c645c1a1a65b3d4c09144c11a65b1,0x1a1307c298d6cc76c5966091a68f5c11,0x6e96727c67a6618a96c37c61a6b17c09,0xd6c66d26c50b6116bd4c6903cfb095b9,0xdad69225922219222d37c202091407c9,0x122264d4c22b9e14c6203c22b93e1ce9,0x67a622217cb9507ce9ad6cd76c692e26,0x47cfb09a8f61a101f6047ca98e37cead,0x2cc9196fc9e4f1b0b61547c6447c6881,0xb06766c614b5c745c09244c1f14c0986,0x1b88147cc17c09317c1707cde6cf76c8,0xd1d962c10d8e1c8cf34f5947c5847c58,0xc10d024c8b58e47c1a58c47ca958a47c,0xf56c58086cff2c510d5b5c845cd1d344,0x68057cead6d17cd1d417c10d807cee6c,0xc8a9257ca98647c6fb09444c61a1124c,0x5c6be912909a62c19e1ca944f0b61357,0xc1fe6ca9dd6c286cf2f67e6c616b5c94,0x1ea95e9529a9257ca95447ce17c09517,0x98b5e9a91a5293e3be9e92929a95457c,0x1f6e9e92929a95a9a9ed6c386c1950e2,0xfb09a45c6857ca9757c29124c68557c0,0x2c11a2954f0b61a1a129357c61b547c6,0x1a61a619b5cd45c1a1a09544c11a09b6,0x8957ca8f6f17c091a1907c29fd6c486c,0xafb0916e96947c61a1a45c83be9444c6,0xa61e45cfb097a1224c097a111fe928d7,0xf2c506fb09617c1a07ce90e6c586c267,0x5097a11aa97fd695265951a6195f2f6f,0x1a511a1aa96637c5097a11a127c6b27c,0xfb091a1b07ca91e6c686c7a68b51a6]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := (s13_d_8_0 ++ (s13_d_8_1 ++ s13_d_8_2))
theorem s13_l_8 : LevelNA s13_T 8 s13_d_8 := (LevelNA_append s13_l_8_0 (LevelNA_append s13_l_8_1 s13_l_8_2))
def s13_x_8 := toC16 s13_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_8 : 262 = s13_d_8.length := by decide +kernel
def s13_d_9 : List (List Nat) := decSt W_tab 408 [0x29419c24bf62,0x29419c802eb3,0x29419c24bf5f,0x29419c24bf5b,0x29419c24bf56,0x66ed39537b73,0x29419c24fa43,0x29419c24e723,0x29419c24cda3,0x22b5be8d57b73,0x29419c33fb33,0x19d2c4eb33,0x29419c527633,0x29420562ef73,0x29419c24bf4e,0x19e2e47b76,0x29419c24bf51,0x19e2e47d11,0x19e2e70755,0x19d2b5af53,0x29419c24bf4f,0x20465ebf4f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelNA s13_T 9 s13_d_9 := levelStepA_fast (nl := 262) (nx := s13_x_8) (decHints s13_P 912 [0x393d01964d198883d02b772d059314d0,0xd0734d324d38f5d1933d19719323d070,0x77331964d198845d706d382d1984d074,0xb6919a9d719198193191936d2e19826d,0x4d08c3d77331e198a3d772e31919b9de,0x99d00e59393d08846d06999d75d01931,0x8bf099d77d2e59394d385d5959856d0,0x2d75d019772d088f9d99d595995d366d,0x9bbf2b7889bf00e6902d0708897d0590,0x3f0cbf06943f6902d4ed69a7d2b73ed6,0x6d019901c83d0863f69695ed02ddbf75,0x8873f73d001d026d06973d97d05901d4,0x73dbed01d8aed01d8888ed73d86d01d8,0x8abcb23d882ad73d1ad01d88ced0b3f0,0x88fed81deed60dd3f8873f81d89bf60d,0x1dd7d5960d81fd60dc7d60d8ebf19888,0x884fd81d14f60d8886ad6981d888fbf8,0xd36b38ad3fb7ed7abf5981933314d388,0x59319338aad7a4d2e81931930e59339a,0xb86d69bbf6b385d1977772d788bad759,0xd69b6d691970e691937754d75938ad7f,0x83d88dad696918d37197786fd696b3ca,0x39ad44f8fb8ed73ed3cb36d1933d82cf,0x8fd38828d0e1979c0c1932b754d54f59,0x31919884bd7c5d33bd198881bd79fd38,0x778193192e328d5e193cf19a5d9ed773,0x23f5d1919838d773319198cfd6919719,0x938ad2ebf83f6969a7d690e59874f75d,0x3e598884f237fd6969b6d690e59858d1,0xcf69695959e61c2c4f38b4f69696bd69,0xe59d4f37cf4ad93f0e598171c343d85,0x4d8e4f595988abd388bd0e5987bd30bd,0xbdc7d8aed51d4ed59598ffd46de71c32,0xfb6951d84fdbd388fd3cad5981939adc,0x4d88fbd51d595988e4d3805f51debd3e,0x7fbd7dbed6943f69815f97d2a1d77d73,0xd696bd6959a1d84f279fd696919754d2,0xc69693cd22cda1de6d780cd0e69a1deb,0xbcf0835f6908991c5908acf190888391,0xb86adced0baba53f03a3a66d089b84d0,0x45fba0cd3a05f3aabab8b1bdba6fd3aa,0x3ae7d885fba5cd3a8888865fba55f3a8,0xd5930fba1cd3ad4d3aabab8bafdba08d,0x90e1980e1950f0e19886cdba40f3a898,0x193197adc3f7733191982d1960f0eeb6,0x8b8d7733bb45f772e319193bd0e1970e,0x4f3fdded7dbf395d7cd19719319d5f19,0x988c8d770f3bbf91c8197e6d3e4d3abc,0x9fa2cd3c5d318d14f1adfa5ed306d6e5,0xdf9d745d6e6988f5ffa70f3bb55f595,0x8d7bb65ffb6940dfbd74bd78b4fd2ad4,0x89c1c591a80df19888888881bf5f40dc,0xad1a7b80cf844d7a63f1adb7b55d697a,0xa7a8391c1a1a8d6d1abbbb82b8b4d7ad,0xd1c1a8888bb80f7aecf1a4b2bbb10f7,0xbb6cf7aead1aa6d7a801c1adb7b16d7a,0x90f7afcf1a4b2bbb75f59d0f1a]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
def s13_x_9 := toC16 s13_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_9 : 22 = s13_d_9.length := by decide +kernel
def s13_d_10 : List (List Nat) := decSt W_tab 408 [0x19e2e47b73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_10 : LevelNA s13_T 10 s13_d_10 := levelStepA_fast (nl := 22) (nx := s13_x_9) (decHints s13_P 31 [0x5988833d6923d598857d6947d598814d,0x8816d6955d5988884d6974d5934d]) s13_cfg s13_l_9 s13_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 11 := lowSearchA s13_B s13_l_10 (by decide +kernel)

def s14_T : Nat := 15905266929703194624
def s14_R : List Nat := [0,1,2,3,4,5]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,8,12),(3,4,12),(4,1,17),(5,10,42)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (17361641481138401520,11,[1,4,3,5,0]) := mkSliceA (w := 4) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceDA := [(17361641481138401520,11,[1,4,3,5,0])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[12,20,29,43,46,51,52,53,63],[4,8,11,13,14,22,35,41,48,50,61])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4096,1048576,536870912,8796093022208,70368744177664,2251799813685248,4503599627370496,9007199254740992,9223372036854775808]
def s14_QM : List Nat := [16,256,2048,8192,16384,4194304,34359738368,2199023255552,281474976710656,1125899906842624,2305843009213693952]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_11 : List (List Nat) := decSt W_tab 408 [0x105919ba56fb73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_11 : LevelNA s14_T 11 s14_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x1bfe0]) s14_cfg (LevelNA_nil s14_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 12 := lowSearchA s14_B s14_l_11 (by decide +kernel)

def T_raw : Nat := 15905266929703194624
def wit : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s14_B (by change LowNA s14_R s14_T 12; exact s14_L) h hlt

end PEqualNP.Outside.V_meta_130233__k12

theorem PEqualNP.Outside.V_meta_130233__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15905266929703194624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15905266929703194624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130233__k12.upper, PEqualNP.Outside.V_meta_130233__k12.lower⟩

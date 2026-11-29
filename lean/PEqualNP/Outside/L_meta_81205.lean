import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81205

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [8, 13]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.and, [15, 18]⟩,
    ⟨GateOp.and, [5, 19]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩,
    ⟨GateOp.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_81205

open PEqualNP.Outside.L_meta_81205 in
theorem PEqualNP.Outside.L_meta_81205 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7829899986 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71756

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [17, 6]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [20, 18]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_71756

open PEqualNP.Outside.L_meta_71756 in
theorem PEqualNP.Outside.L_meta_71756 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495586 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

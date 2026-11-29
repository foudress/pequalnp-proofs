import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70555

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [19, 15]⟩,
    ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_70555

open PEqualNP.Outside.L_meta_70555 in
theorem PEqualNP.Outside.L_meta_70555 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229603 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

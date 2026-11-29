import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70111

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.and, [16, 13]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.and, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70111

open PEqualNP.Outside.L_meta_70111 in
theorem PEqualNP.Outside.L_meta_70111 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787905 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

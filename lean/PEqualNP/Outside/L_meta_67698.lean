import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67698

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [13, 18]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.and, [16, 10]⟩,
    ⟨GateOp.and, [17, 11]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_67698

open PEqualNP.Outside.L_meta_67698 in
theorem PEqualNP.Outside.L_meta_67698 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19989399696 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

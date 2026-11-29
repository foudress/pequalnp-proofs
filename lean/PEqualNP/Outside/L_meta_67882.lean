import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67882

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [20, 7]⟩,
    ⟨GateOp.and, [3, 21]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 4]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_67882

open PEqualNP.Outside.L_meta_67882 in
theorem PEqualNP.Outside.L_meta_67882 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52599622885 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

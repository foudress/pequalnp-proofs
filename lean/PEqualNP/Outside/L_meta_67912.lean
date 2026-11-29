import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67912

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.and, [18, 10]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_67912

open PEqualNP.Outside.L_meta_67912 in
theorem PEqualNP.Outside.L_meta_67912 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26065308519 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

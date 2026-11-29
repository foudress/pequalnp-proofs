import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68366

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [20, 10]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_68366

open PEqualNP.Outside.L_meta_68366 in
theorem PEqualNP.Outside.L_meta_68366 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9006925954 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

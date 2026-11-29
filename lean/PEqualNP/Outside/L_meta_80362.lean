import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80362

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [15, 13]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.or, [17, 13]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.and, [12, 9]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80362

open PEqualNP.Outside.L_meta_80362 in
theorem PEqualNP.Outside.L_meta_80362 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62356966711 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [3, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141059_aux

theorem PEqualNP.Outside.L_meta_141059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000695107498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141059_aux.witness, PEqualNP.Outside.L_meta_141059_aux.basis, by decide, ?_⟩
  decide +kernel

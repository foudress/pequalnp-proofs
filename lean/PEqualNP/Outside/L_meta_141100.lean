import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141100_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [8, 5]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141100_aux

theorem PEqualNP.Outside.L_meta_141100 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072850508812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141100_aux.witness, PEqualNP.Outside.L_meta_141100_aux.basis, by decide, ?_⟩
  decide +kernel

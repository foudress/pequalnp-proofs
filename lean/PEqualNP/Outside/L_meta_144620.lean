import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144620_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 2]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144620_aux

theorem PEqualNP.Outside.L_meta_144620 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640450330521600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144620_aux.witness, PEqualNP.Outside.L_meta_144620_aux.basis, by decide, ?_⟩
  decide +kernel

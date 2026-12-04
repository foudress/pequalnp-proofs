import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144810_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 1]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144810_aux

theorem PEqualNP.Outside.L_meta_144810 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451553107345407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144810_aux.witness, PEqualNP.Outside.L_meta_144810_aux.basis, by decide, ?_⟩
  decide +kernel

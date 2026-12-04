import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [1, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145418_aux

theorem PEqualNP.Outside.L_meta_145418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269341880143040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145418_aux.witness, PEqualNP.Outside.L_meta_145418_aux.basis, by decide, ?_⟩
  decide +kernel

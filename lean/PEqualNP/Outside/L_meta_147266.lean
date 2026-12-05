import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147266_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147266_aux

theorem PEqualNP.Outside.L_meta_147266 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757382013894848752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_147266_aux.witness, PEqualNP.Outside.L_meta_147266_aux.basis, by decide, ?_⟩
  decide +kernel

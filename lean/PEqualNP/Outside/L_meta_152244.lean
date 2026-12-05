import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152244_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152244_aux

theorem PEqualNP.Outside.L_meta_152244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293822573343932416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152244_aux.witness, PEqualNP.Outside.L_meta_152244_aux.basis, by decide, ?_⟩
  decide +kernel

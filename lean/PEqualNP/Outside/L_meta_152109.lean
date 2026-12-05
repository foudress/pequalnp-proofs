import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152109_aux

theorem PEqualNP.Outside.L_meta_152109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8830452763146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152109_aux.witness, PEqualNP.Outside.L_meta_152109_aux.basis, by decide, ?_⟩
  decide +kernel

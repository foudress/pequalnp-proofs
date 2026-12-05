import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147365_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147365_aux

theorem PEqualNP.Outside.L_meta_147365 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322298244140803 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147365_aux.witness, PEqualNP.Outside.L_meta_147365_aux.basis, by decide, ?_⟩
  decide +kernel

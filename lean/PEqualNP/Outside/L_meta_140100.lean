import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140100_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 1]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140100_aux

theorem PEqualNP.Outside.L_meta_140100 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10127624197330734220 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140100_aux.witness, PEqualNP.Outside.L_meta_140100_aux.basis, by decide, ?_⟩
  decide +kernel

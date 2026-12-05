import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143716_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143716_aux

theorem PEqualNP.Outside.L_meta_143716 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422630688490149120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143716_aux.witness, PEqualNP.Outside.L_meta_143716_aux.basis, by decide, ?_⟩
  decide +kernel

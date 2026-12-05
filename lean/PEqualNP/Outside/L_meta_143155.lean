import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143155_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [2, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143155_aux

theorem PEqualNP.Outside.L_meta_143155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362863708270832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143155_aux.witness, PEqualNP.Outside.L_meta_143155_aux.basis, by decide, ?_⟩
  decide +kernel

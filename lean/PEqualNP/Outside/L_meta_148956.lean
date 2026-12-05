import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148956_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148956_aux

theorem PEqualNP.Outside.L_meta_148956 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700867558985165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148956_aux.witness, PEqualNP.Outside.L_meta_148956_aux.basis, by decide, ?_⟩
  decide +kernel

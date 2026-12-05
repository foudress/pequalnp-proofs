import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148908_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148908_aux

theorem PEqualNP.Outside.L_meta_148908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738576151390890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148908_aux.witness, PEqualNP.Outside.L_meta_148908_aux.basis, by decide, ?_⟩
  decide +kernel

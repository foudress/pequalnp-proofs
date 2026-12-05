import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148815_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148815_aux

theorem PEqualNP.Outside.L_meta_148815 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777218572831999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_148815_aux.witness, PEqualNP.Outside.L_meta_148815_aux.basis, by decide, ?_⟩
  decide +kernel

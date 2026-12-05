import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148718_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148718_aux

theorem PEqualNP.Outside.L_meta_148718 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776119077994495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148718_aux.witness, PEqualNP.Outside.L_meta_148718_aux.basis, by decide, ?_⟩
  decide +kernel

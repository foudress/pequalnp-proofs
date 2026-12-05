import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159369_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159369_aux

theorem PEqualNP.Outside.L_meta_159369 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264913582878975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159369_aux.witness, PEqualNP.Outside.L_meta_159369_aux.basis, by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147173_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147173_aux

theorem PEqualNP.Outside.L_meta_147173 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107620590713245455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147173_aux.witness, PEqualNP.Outside.L_meta_147173_aux.basis, by decide, ?_⟩
  decide +kernel

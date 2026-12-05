import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151812_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151812_aux

theorem PEqualNP.Outside.L_meta_151812 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (537906892471533567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151812_aux.witness, PEqualNP.Outside.L_meta_151812_aux.basis, by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151051_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151051_aux

theorem PEqualNP.Outside.L_meta_151051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868018275778556915 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151051_aux.witness, PEqualNP.Outside.L_meta_151051_aux.basis, by decide, ?_⟩
  decide +kernel

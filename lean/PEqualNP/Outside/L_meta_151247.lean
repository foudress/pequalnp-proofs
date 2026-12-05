import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151247_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151247_aux

theorem PEqualNP.Outside.L_meta_151247 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978206542336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151247_aux.witness, PEqualNP.Outside.L_meta_151247_aux.basis, by decide, ?_⟩
  decide +kernel

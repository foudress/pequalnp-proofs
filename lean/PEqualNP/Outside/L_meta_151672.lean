import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151672_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151672_aux

theorem PEqualNP.Outside.L_meta_151672 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613231825780991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151672_aux.witness, PEqualNP.Outside.L_meta_151672_aux.basis, by decide, ?_⟩
  decide +kernel

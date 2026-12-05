import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151160_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151160_aux

theorem PEqualNP.Outside.L_meta_151160 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249790986615521280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_151160_aux.witness, PEqualNP.Outside.L_meta_151160_aux.basis, by decide, ?_⟩
  decide +kernel

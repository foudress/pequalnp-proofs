import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147801_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147801_aux

theorem PEqualNP.Outside.L_meta_147801 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378064183671128064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147801_aux.witness, PEqualNP.Outside.L_meta_147801_aux.basis, by decide, ?_⟩
  decide +kernel

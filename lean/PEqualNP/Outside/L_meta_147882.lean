import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147882_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147882_aux

theorem PEqualNP.Outside.L_meta_147882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223653509684068351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147882_aux.witness, PEqualNP.Outside.L_meta_147882_aux.basis, by decide, ?_⟩
  decide +kernel

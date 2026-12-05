import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141430_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141430_aux

theorem PEqualNP.Outside.L_meta_141430 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1342197760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141430_aux.witness, PEqualNP.Outside.L_meta_141430_aux.basis, by decide, ?_⟩
  decide +kernel

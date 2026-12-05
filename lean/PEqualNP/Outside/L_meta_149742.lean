import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149742_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149742_aux

theorem PEqualNP.Outside.L_meta_149742 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214283448575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149742_aux.witness, PEqualNP.Outside.L_meta_149742_aux.basis, by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144724_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144724_aux

theorem PEqualNP.Outside.L_meta_144724 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555027897548800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144724_aux.witness, PEqualNP.Outside.L_meta_144724_aux.basis, by decide, ?_⟩
  decide +kernel

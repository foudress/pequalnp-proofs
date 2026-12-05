import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141050_aux

theorem PEqualNP.Outside.L_meta_141050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4543006125167738880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141050_aux.witness, PEqualNP.Outside.L_meta_141050_aux.basis, by decide, ?_⟩
  decide +kernel

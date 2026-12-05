import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157238_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157238_aux

theorem PEqualNP.Outside.L_meta_157238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2377655408417251583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157238_aux.witness, PEqualNP.Outside.L_meta_157238_aux.basis, by decide, ?_⟩
  decide +kernel

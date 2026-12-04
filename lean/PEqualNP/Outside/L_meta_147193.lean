import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147193_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147193_aux

theorem PEqualNP.Outside.L_meta_147193 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085367506102701056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147193_aux.witness, PEqualNP.Outside.L_meta_147193_aux.basis, by decide, ?_⟩
  decide +kernel

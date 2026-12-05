import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144931_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [8, 0]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144931_aux

theorem PEqualNP.Outside.L_meta_144931 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11719107997039853568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144931_aux.witness, PEqualNP.Outside.L_meta_144931_aux.basis, by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144565_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144565_aux

theorem PEqualNP.Outside.L_meta_144565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427653544902656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144565_aux.witness, PEqualNP.Outside.L_meta_144565_aux.basis, by decide, ?_⟩
  decide +kernel

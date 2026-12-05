import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144203_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144203_aux

theorem PEqualNP.Outside.L_meta_144203 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14371987928596287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144203_aux.witness, PEqualNP.Outside.L_meta_144203_aux.basis, by decide, ?_⟩
  decide +kernel

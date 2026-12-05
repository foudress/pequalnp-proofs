import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144225_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144225_aux

theorem PEqualNP.Outside.L_meta_144225 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14253828841818539471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144225_aux.witness, PEqualNP.Outside.L_meta_144225_aux.basis, by decide, ?_⟩
  decide +kernel

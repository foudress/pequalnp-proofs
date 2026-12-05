import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148964_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148964_aux

theorem PEqualNP.Outside.L_meta_148964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14178673875117703296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_148964_aux.witness, PEqualNP.Outside.L_meta_148964_aux.basis, by decide, ?_⟩
  decide +kernel
